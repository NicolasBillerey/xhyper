/*
We perform the elimination procedure described in Section 7 "First case solutions" using the approach developped in the Appendix.

For each prime R_MIN <= r < R_LIMIT and each even weight 8 <= k <= r+1 with k=12 omitted, we use the list of auxialliary primes provided by the file Data_Legendre.m to check the numerical criterion from the Appendix.
*/


R_MIN := 5;
R_LIMIT := 1000;


assert R_MIN ge 5;
assert R_MIN lt R_LIMIT;
assert R_LIMIT le 1000;

// -----------------------------------------------------------------------------
// 1. Exact linear algebra and modular-form q-expansions
// -----------------------------------------------------------------------------
// Matrices act on column coordinate vectors in the integral basis.
// Purpose: Return a column-basis matrix for the right kernel of M and verify the kernel identity.
function LDRightKernel(M)
    if Ncols(M) eq 0 then
        return ZeroMatrix(BaseRing(M),0,0);
    end if;
    K := Transpose(NullspaceMatrix(Transpose(M)));
    assert M*K eq ZeroMatrix(BaseRing(M),Nrows(M),Ncols(K));
    return K;
end function;

// Purpose: Compute the residue degree of q in Q(zeta_r)^+ from the order of q modulo r.
function LDResidueDegree(q,r)
    m := Order(GF(r)!q);
    return IsEven(m) select m div 2 else m;
end function;

// Purpose: List the eligible residual primes in the selected interval for which 2 is inert in Q(zeta_r)^+.
function LDPrimeList(lo,hi_exclusive)
    lo := Maximum(lo,5);
    hi := Minimum(hi_exclusive-1,2999);
    if hi lt lo then return [Integers() | ]; end if;
    candidates := [r : r in PrimesUpTo(hi) | r ge lo];
    return [r : r in candidates | LDResidueDegree(2,r) eq (r-1) div 2];
end function;

// Purpose: Build the level-2 q-expansion generators A_2, D_4, F_8 and D_4/A_2^2 modulo r to the requested precision.
function LDGenerators(r,N)
    F := GF(r); P<Q> := PolynomialRing(F); modulus := Q^(N+1);
    sig1 := [F!0 : n in [0..N]];
    sig3 := [F!0 : n in [0..N]];
    for d in [1..N] do
        t := F!d; t3 := t^3;
        for n in [d..N by d] do
            sig1[n+1] +:= t; sig3[n+1] +:= t3;
        end for;
    end for;
    ac := [24*t : t in sig1]; ac[1] := 1;
    for n in [2..N by 2] do ac[n+1] -:= 48*sig1[n div 2+1]; end for;
    ec := [240*t : t in sig3]; ec[1] := 1;
    A := P!ac; E4 := P!ec;
    A2 := A^2 mod modulus;
    D := ((E4-A2)/(F!192)) mod modulus;
    H := (D*(A2-64*D)) mod modulus;
    Ratio := (D*InverseMod(A2,modulus)) mod modulus;
    assert Coefficient(A,0) eq 1;
    assert Coefficient(D,0) eq 0 and Coefficient(D,1) eq 1;
    assert Coefficient(H,0) eq 0 and Coefficient(H,1) eq 1;
    return A,D,H,Ratio;
end function;

// Purpose: Compute a nonnegative integral power of a truncated power series modulo the supplied q-adic modulus.
function LDPowerMod(A,e,m)
    a := A mod m; b := Parent(A)!1;
    while e gt 0 do
        if IsOdd(e) then b := (a*b) mod m; end if;
        e := e div 2;
        if e gt 0 then a := a^2 mod m; end if;
    end while;
    return b;
end function;

// Purpose: Construct the explicit integral level-2 cusp-form basis at weight k to the requested q-expansion precision.
function LDBasis(k,N,A,H,Ratio)
    P := Parent(A); Q := P.1; modulus := Q^(N+1);
    d := k div 4-1; s := (k-8) div 2;
    b := ((H mod modulus)*LDPowerMod(A,s,modulus)) mod modulus;
    R := Ratio mod modulus; B := [b];
    for j in [2..d] do b := (b*R) mod modulus; Append(~B,b); end for;
    return B;
end function;

// Purpose: Form the matrix of the first n positive Fourier coefficients of the current basis.
function LDExpansionMatrix(B,n)
    F := BaseRing(Parent(B[1]));
    d := #B;
    C := ZeroMatrix(F,n,d);
    for i in [1..n] do
        for j in [1..d] do
            C[i,j] := Coefficient(B[j],i);
        end for;
    end for;
    return C;
end function;

// Purpose: Construct the Hecke matrix T_ell from q-expansions and verify it using two extra Fourier coefficients.
function LDHecke(B,ell,k,Cinv,Cfull)
    F := BaseRing(Parent(B[1])); d := #B; ncheck := d+2;
    Y := ZeroMatrix(F,ncheck,d);
    scalar := (F!ell)^(k-1);
    for n in [1..ncheck] do
        for j in [1..d] do
            Y[n,j] := Coefficient(B[j],ell*n);
            if ell ne 2 and n mod ell eq 0 then
                Y[n,j] +:= scalar*Coefficient(B[j],n div ell);
            end if;
        end for;
    end for;
    T := Cinv*Submatrix(Y,1,1,d,d);
    // Two additional Fourier coefficients check the matrix construction.
    assert Cfull*T eq Y;
    return T;
end function;

// Purpose: Evaluate the Frobenius trace recurrence B_f(x,D) for a scalar trace x and determinant D.
function LDBaseChangeScalar(x,D,f)
    a := Parent(x)!2; b := x;
    for j in [2..f] do t := x*b-D*a; a := b; b := t; end for;
    return b;
end function;

// Purpose: Compute the allowed residual base-change trace set C_(q,r), including multiplicative and Legendre-family contributions.
function LDLegendreSet(q,r)
    assert IsPrime(q) and IsOdd(q) and q ne r;
    Fr := GF(r); Fq := GF(q); f := LDResidueDegree(q,r);
    C := {Fr | };
    for a in [q+1,-q-1] do
        c := LDBaseChangeScalar(Fr!a,Fr!q,f);
        Include(~C,c); Include(~C,-c);
    end for;
    params := {Fq | };
    for u in Fq do
        if u eq 0 then continue; end if;
        z := Fq!1+u^r;
        if z ne 0 then Include(~params,z^-1); end if;
    end for;
    for t in params do
        E := EllipticCurve([Fq!0,-(1+t),Fq!0,t,Fq!0]);
        c := LDBaseChangeScalar(Fr!TraceOfFrobenius(E),Fr!q,f);
        Include(~C,c); Include(~C,-c);
    end for;
    return <f,Sort([Integers()!c : c in C])>;
end function;

// Purpose: Intersect the current column subspace W with ker P_(q,r,k)(T_q) using the restricted characteristic polynomial.
function LDImposeLegendre(W,T,q,k,trace_data)
    F := BaseRing(T); m := Ncols(W);
    if m eq 0 then return W; end if;
    TW := T*W;
    ok, sol := IsConsistent(Transpose(W),Transpose(TW));
    assert ok;
    M := Transpose(sol);
    assert W*M eq TW;
    P<X> := PolynomialRing(F);
    h := P!CharacteristicPolynomial(M);
    a := P!2; b := X mod h; D := (F!q)^(k-1);
    for j in [2..trace_data[1]] do
        t := (X*b-D*a) mod h; a := b; b := t;
    end for;
    polynomial := P!1;
    for c in trace_data[2] do
        polynomial := (polynomial*(b-(F!c))) mod h;
    end for;
    // Cayley-Hamilton and Bezout give ker P(M)=ker gcd(P,h)(M).
    // Multiplicities are retained: no squarefree or eigenvalue approximation.
    g := GCD(h,polynomial);
    if Degree(g) eq 0 then return ZeroMatrix(F,Nrows(W),0); end if;
    if Degree(g) eq m then return W; end if;
    I := IdentityMatrix(F,m); G := ZeroMatrix(F,m,m);
    for j in [Degree(g)..0 by -1] do G := G*M+Coefficient(g,j)*I; end for;
    return W*LDRightKernel(G);
end function;

// Purpose: Return the required even weights 8 <= k <= r+1 with k=12 omitted.
function LDWeights(r)
    if r+1 lt 8 then return [Integers() | ]; end if;
    return [k : k in [8..r+1 by 2] | k ne 12];
end function;

// -----------------------------------------------------------------------------
// 2. Finalized minimized certificate data
// -----------------------------------------------------------------------------
// The data file must be in the same directory as this verifier when Magma is run.
load "Data_Legendre.m";

// -----------------------------------------------------------------------------
// 3. Verification of the selected range
// -----------------------------------------------------------------------------
L := LDPrimeList(R_MIN,R_LIMIT);
required := 0;
for r in L do
    assert IsDefined(CertificateData,r);
    weights := LDWeights(r);
    data := CertificateData[r];
    assert #data eq #weights;
    for j in [1..#weights] do
        assert data[j][1] eq weights[j];
        qs := data[j][2];
        assert #qs gt 0;
        assert &and [IsPrime(q) and IsOdd(q) and q ne r : q in qs];
    end for;
    required +:= #weights;
end for;



certified := 0; started := Cputime();
for r in L do
    weights := LDWeights(r);
    data := CertificateData[r];
    if #weights eq 0 then
        printf "PRIME_VERIFIED r=%o VACUOUS\n",r;
        continue;
    end if;

    // Determine once the maximum q-expansion precision needed for this r.
    F := GF(r); maxd := Maximum(weights) div 4-1;
    baseN := 3*(maxd+2); N := baseN;
    for item in data do
        k := item[1]; qs := item[2];
        N := Maximum(N,Maximum(qs)*(k div 4+1));
    end for;

    A,D,H,Ratio := LDGenerators(r,N);
    P := Parent(A); Q := P.1; basemod := Q^(baseN+1);
    Abase := A mod basemod; Dbase := D mod basemod;
    B := [H mod basemod]; last := B[1];

    // C_(q,r) is independent of k, so cache it once per auxiliary q for this r.
    Ccache := AssociativeArray(Integers());
    jweight := 0;
    printf "\n *********\nChecking the prime r = %o; Number of weights to be considered = %o \n",
           r,#weights;

    // Update the basis incrementally as k increases instead of rebuilding it.
    for s in [0..(Maximum(weights)-8) div 2] do
        k := 8+2*s;
        if s gt 0 then
            B := [(b*Abase) mod basemod : b in B];
            if IsEven(s) then
                last := (last*Dbase) mod basemod;
                Append(~B,last);
            end if;
        end if;
        if k eq 12 then continue; end if;

        jweight +:= 1;
        assert weights[jweight] eq k;
        assert data[jweight][1] eq k;
        qs := data[jweight][2];

        d := #B; assert d eq k div 4-1;
        Cfull := LDExpansionMatrix(B,d+2);
        C0 := Submatrix(Cfull,1,1,d,d);
        assert &and [C0[j,j] eq 1 : j in [1..d]];
        assert &and [C0[i,j] eq 0 : i,j in [1..d] | i lt j];
        Cinv := C0^-1;

        U := LDHecke(B,2,k,Cinv,Cfull);
        W := LDRightKernel(U^2-(F!2)^(k-2)*IdentityMatrix(F,d));
        //printf "\n*****\nWEIGHT_START r=%o k=%o full=%o after_U2=%o fixed_qs=%o\n",
        //       r,k,d,Ncols(W),qs;
        printf "\n*****\nChecking r = %o and k = %o; Auxilliary primes = %o\n",
               r,k,qs;
        need := Maximum(qs)*(d+2);
        if need le baseN then
            Bwork := B;
        else
            Bwork := LDBasis(k,need,A,H,Ratio);
            assert LDExpansionMatrix(Bwork,d+2) eq Cfull;
        end if;

        for q in qs do
            if Ncols(W) eq 0 then break; end if;
            if not IsDefined(Ccache,q) then
                Ccache[q] := LDLegendreSet(q,r);
            end if;
            T := LDHecke(Bwork,q,k,Cinv,Cfull);
            before := Ncols(W);
            W := LDImposeLegendre(W,T,q,k,Ccache[q]);
            //printf "  q=%o f_q=%o C=%o dimension=%o->%o\n",
            //       q,Ccache[q][1],Ccache[q][2],before,Ncols(W);
            printf "  q = %o dimension = %o->%o\n",
                   q,before,Ncols(W);
        end for;

        if Ncols(W) ne 0 then
            printf "CERTIFICATE_FAILURE r=%o k=%o final_dimension=%o\n",
                   r,k,Ncols(W);
        end if;
        assert Ncols(W) eq 0;
        certified +:= 1;
        //printf "VERIFIED r=%o k=%o final_dimension=0\n",r,k;
        printf "VERIFIED r = %o k = %o \n",r,k;

    end for;

    assert jweight eq #weights;
    printf "\n ***** PRIME VERIFIED r = %o ***** \n",r;
end for;

assert certified eq required;
if #L eq 0 then
    print "NO ELIGIBLE RESIDUAL PRIMES IN THE SELECTED INTERVAL";
else
    printf "Verified %o weight spaces; CPU=%o\n",
           certified,Cputime(started);
end if;
