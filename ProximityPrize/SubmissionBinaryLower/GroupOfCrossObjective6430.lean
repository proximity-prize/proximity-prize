-- Keep memory-intensive proofs sequential on the verifier.
import ProximityPrize.SubmissionBinaryLower.GroupOfBetaKernelNativeFrobenius
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstDeep6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalSLowerLocal6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSmallCredit6435
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerWall1Cuts6430
import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogCompanion6430
import ProximityPrize.SubmissionBinaryLower.NativeCompanionProjection6430

-- Source unit NativeAlphaSmallNative6407.lean
section UnitOfNativeAlphaSmallNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : Ndom≠0 := fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega

private theorem node_source_order (x : L) (γ : K) (γn : γ≠0) (d source G₀ : K[X])
    (sep : source.Separable) (Gn : G₀≠0)
    (loc : Ndom*d^4=(C γ)^4*source+G₀^4) (node : ord x (ext (planeMap Ndom))=1) :
    ord x (ext (planeMap source))=(if 0 < ord x (ext (planeMap G₀)) then 1 else 0) := by
  let μ := jK γ
  let yy := (source.map jK).eval x
  let gg := (G₀.map jK).eval x
  have μn : μ≠0 := (_root_.map_ne_zero jK).mpr γn
  have Mp : (Ndom.map jK).rootMultiplicity x=1 := by
    rw [extended_polynomial_order] at node
    exact_mod_cast node
  have mzero : (Ndom.map jK).eval x=0 :=
    (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr Mn)).mp (by omega)
  have h := congrArg (fun p : K[X] => (p.map jK).eval x) loc
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,
    eval_mul,eval_add,eval_pow,eval_C,mzero,zero_mul] at h
  change 0=μ^4*yy+gg^4 at h
  have Yhi := rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  have YN := (sep.map (f:=jK)).ne_zero
  have Gmap := (Polynomial.map_ne_zero_iff (jK).injective).mpr Gn
  rw [extended_polynomial_order,extended_polynomial_order]
  by_cases z : gg=0
  · have yp : yy=0 := (mul_eq_zero.mp (by simpa only [z,zero_pow (by decide : (4:ℕ)≠0),add_zero] using h.symm)).resolve_left
      (pow_ne_zero _ μn)
    have yval := (rootMultiplicity_pos YN).mpr yp
    have gval := (rootMultiplicity_pos Gmap).mpr z
    rw [if_pos (by exact_mod_cast gval)]
    omega
  · have yp : yy≠0 := fun e => pow_ne_zero 4 z (by rw [e,mul_zero,zero_add] at h; exact h.symm)
    rw [rootMultiplicity_eq_zero yp,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]

private theorem slope_eval_shifted {D : KerD45Data} (s : KerD45Syzygy D) (y : K) :
    let v := planeValue s+planeMap (C y)
    (D.f1.map planeMap).eval (planeValue s)=planeMap (D.gj 2)*v^4+
      planeMap (D.gj 1)*v^2+planeMap (D.f1.eval (C y)) := by
  rw [(mapped_native_contact_forms s).1,native_quartic_at_scalar]
  simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
  exact (quartic_translate_unchanged _ _ _ _ _).symm

private theorem coprime_orders (x : L) (p q : K[X]) (pn : p≠0) (qn : q≠0)
    (h : IsCoprime p q) : ord x (ext (planeMap p))=0 ∨ ord x (ext (planeMap q))=0 := by
  rw [extended_polynomial_order,extended_polynomial_order]
  by_contra! bad
  have pm := (Polynomial.map_ne_zero_iff (jK).injective).mpr pn
  have qm := (Polynomial.map_ne_zero_iff (jK).injective).mpr qn
  have pr : (p.map jK).eval x=0 := (rootMultiplicity_pos pm).mp (by omega)
  have qr : (q.map jK).eval x=0 := (rootMultiplicity_pos qm).mp (by omega)
  obtain ⟨u,v,e⟩ := h
  have eq := congrArg (fun z : K[X] => (z.map jK).eval x) e
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
    eval_mul,eval_one,pr,qr,mul_zero,add_zero] at eq
  exact zero_ne_one eq

private theorem source_coprime_den {F : Type*} [Field F] (c n d : F[X])
    (cop : IsCoprime n d) : IsCoprime (alphaY c n d) d := by
  obtain ⟨u,v,h⟩ : IsCoprime (n^4) d := cop.pow_left
  refine ⟨u,v-u*d^3*(Polynomial.X+c^2*Polynomial.X^2),?_⟩
  unfold alphaY
  linear_combination h

private theorem left_of_three_terms (x : L) {a b c v : G}
    (an : a≠0) (bn : b≠0) (cn : c≠0)
    (eq : v=a+b+c) (n : ℤ) (vv : v=0 ∨ n≤ord x v) :
    min n (min (ord x b) (ord x c))≤ord x a := by
  have same : a=v+(b+c) := by
    rw [eq]
    linear_combination -(b+c)*CharTwo.two_eq_zero (R:=G)
  have nz : v+(b+c)≠0 := fun z => an (same.trans z)
  have tot := general_ord_add_lower x nz vv
    (show b+c=0 ∨ min (ord x b) (ord x c)≤ord x (b+c) from by
      by_cases h : b+c=0
      · exact Or.inl h
      · exact Or.inr (min_le_ord_add x bn cn h))
  rwa [←same] at tot

private theorem cast_small_power (H : ℕ) (h : H=1 ∨ H=2 ∨ H=4) :
    (H:ℤ)=1 ∨ (H:ℤ)=2 ∨ (H:ℤ)=4 := by
  rcases h with rfl|rfl|rfl <;> decide

/-- Actual per-place terminal estimate at reduced powers one, two, and
four, with the local derivative weight represented by the reduced numerator. -/
theorem native_alpha_small_power_place {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φzero : A.secondPhi B=0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (J : K[X]) (Jn : J≠0) (H : ℕ) (Hcase : H=1 ∨ H=2 ∨ H=4)
    (power : A.secondG B=J^H) (x : L) :
    let nr := ord x (ext (planeMap J))
    2*max 0 (-ord x (ext (nativeShiftedQuotient s q r)))≤
      2*ord x (ext (nativeDeterminantValue p q r))+ord x (ext A.P)+ord x (ext B.next)+
        (H:ℤ)*(nr-nr%2)+10*squarePolarAllowance D x-8*alphaThreeCredit D x-
        2*orderOneCredit D x := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let Q₀ := ext (planeMap q)
  let M := ext (planeMap Ndom)
  let vH := ext ((D.f1.map planeMap).eval (planeValue s))
  let g := ext (planeMap A.G)
  let G₁ := ext (planeMap (A.secondG B))
  let yf := ext (planeMap A.Y)
  let Y₁ := ext (planeMap (alphaY (C A.eta) B.num B.den))
  let f₁ := ext A.layer.next
  let f₂ := ext B.next
  let α := ord x a
  let i := squarePolarAllowance D x
  let c := alphaThreeCredit D x
  let γ := ext (planeMap (C A.gamma))
  let R₀ := ext R
  let T₀ := ext T
  let W := R₀^4+M*T₀^4
  let zd := ext (planeMap B.den)
  have aN : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bN : b≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have MN : M≠0 := (_root_.map_ne_zero ext).mpr (nz _ Mn)
  have Q₀n : Q₀≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have fN : f₁≠0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
  have f₂n : f₂≠0 := (_root_.map_ne_zero ext).mpr B.next_ne
  have γN : γ≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
  have γ0 : ord x γ=0 := extended_constant_order x _
  have Rne : R₀≠0 := (_root_.map_ne_zero ext).mpr Rn
  have Tne : T₀≠0 := (_root_.map_ne_zero ext).mpr Tn
  have zdN : zd≠0 := (_root_.map_ne_zero ext).mpr (nz _ B.den_ne)
  have g₁n := (A.second_G_degree B bn width).1
  have G₁n : G₁≠0 := (_root_.map_ne_zero ext).mpr (nz _ g₁n)
  have Qn : ext A.Q≠0 := (_root_.map_ne_zero ext).mpr (A.second_Q_degree bn width).1
  have yp : A.Y.Separable := alphaY_separable (c:=C A.eta) A.layer.coprime
  have y1p : (alphaY (C A.eta) B.num B.den).Separable := alphaY_separable (c:=C A.eta) B.coprime
  have yn : yf≠0 := (_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
  have y1n : Y₁≠0 := (_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
  have qR : Q₀=f₁*g^2 := by
    have h : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
    simpa only [Q₀,f₁,g,map_mul,map_pow] using congrArg ext h
  have gn : g≠0 := fun z => Q₀n (by rw [qR,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  have qOrd := congrArg (ord x) qR
  rw [ord_mul x fN (pow_ne_zero _ gn),ord_pow x gn] at qOrd
  change ord x Q₀=ord x f₁+2*ord x g at qOrd
  have f₂R : f₁=f₂^2*Y₁ := by
    have h := B.factor
    simpa only [f₁,f₂,Y₁,map_mul,map_pow] using congrArg ext h
  have f₂Ord := congrArg (ord x) f₂R
  rw [ord_mul x (pow_ne_zero _ f₂n) y1n,ord_pow x f₂n] at f₂Ord
  change ord x f₁=2*ord x f₂+ord x Y₁ at f₂Ord
  have ab : a*b=M*(f₁^2*yf) := by
    have aa : planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*nativeBetaCoefficient D := by
      unfold nativeBetaCoefficient
      rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ (nz _ Mn),map_mul]
    rw [A.layer.factor] at aa
    have h : planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*(A.layer.next^2*planeMap A.Y) := aa
    simpa only [a,b,M,f₁,yf,map_mul,map_pow] using congrArg ext h
  have abO := congrArg (ord x) ab
  rw [ord_mul x aN bN,ord_mul x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
    ord_mul x (pow_ne_zero _ fN) yn,ord_pow x fN] at abO
  change ord x a+ord x b=ord x M+(2*ord x f₁+ord x yf) at abO
  have md : rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))) := by
    dsimp only [M]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
  have Md : rationalDerivative M≠0 := md.symm ▸
    (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have Md0 : ord x (rationalDerivative M)=0 := by rw [md,extended_constant_order]
  have Hnorm : vH/a=M^3*R₀^4+M^4*T₀^4 := by
    simpa only [vH,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
  have z0 (p : K[X]) : 0 ≤ ord x (ext (planeMap p)) := by rw [extended_polynomial_order]; positivity
  have a0 : 0 ≤ ord x a := z0 _
  have bo (P : K[X]) (sep : P.Separable) :
      ord x (ext (planeMap P))=0 ∨ ord x (ext (planeMap P))=1 := by
    rw [extended_polynomial_order]
    have h := rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
    omega
  obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩ :=
    native_alpha_shifted_plane_geometry s p0 bn p q r qn p2 q2 r2 cap primitive x
  let V := ext (planeValue s+planeMap (C y))
  let P := ext (planeMap (p+q*C y))
  let cY := ext (planeMap (D.f1.eval (C y)))
  let h := ord x b-e
  let piBound := max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
  have Hform : vH=a*V^4+b*V^2+cY := by
    simpa only [vH,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (slope_eval_shifted s y)
  obtain ⟨Wn,Wl,To⟩ := alpha_second_quartic_orders (a:=a) (b:=b) (c:=cY) (V:=V) (H:=vH)
    (M:=M) (R:=R₀) (T:=T₀) x aN bN MN Tne Md Md0 Hnorm Hform e i m me vO cO
  obtain ⟨u,rU,tU,_⟩ := A.common_companion_of_secondPhi_zero B Φzero
  have un : u≠0 := fun z => Tn (by rw [tU,z,mul_zero])
  let ut := ext u
  have un' : ut≠0 := (_root_.map_ne_zero ext).mpr un
  have extR : R₀=G₁*ut := by simpa only [R₀,G₁,ut,map_mul] using congrArg ext rU
  have extT : T₀=zd*ut := by simpa only [T₀,zd,ut,map_mul] using congrArg ext tU
  have ordR : ord x R₀=ord x G₁+ord x ut := by rw [extR,ord_mul x G₁n un']
  have ordT : ord x T₀=ord x zd+ord x ut := by rw [extT,ord_mul x zdN un']
  have companion : ord x zd+ord x R₀=ord x G₁+ord x T₀ := by linarith only [ordR,ordT]
  have Pn : A.P≠0 := A.cross_ne_of_secondPhi_zero B Φzero (A.phi_ne r p0 p2 q2 r2 norm)
  let WP := ext (planeMap (A.cross B))
  have WPn : WP≠0 := by
    have pEq : ext A.P=f₂*WP^2 := by
      simpa only [f₂,WP,map_mul,map_pow] using congrArg ext (A.cross_eq B)
    intro zero
    exact ((_root_.map_ne_zero ext).mpr Pn) (by rw [pEq,zero,zero_pow (by decide),mul_zero])
  have pO' : P=0 ∨ (m+1)/2+(e-i)≤ord x P := by simpa only [add_sub_assoc] using pO
  obtain ⟨l₀,b₀,_⟩ := A.shifted_odd_plane_equations qn y
  have line : Q₀*V+P=M*a*(γ*R₀)^2 := by
    simpa only [Q₀,V,P,M,a,γ,R₀,map_add,map_mul,map_pow] using congrArg ext l₀
  have polar := alpha_polar_order_rows (a:=a) (p:=P) (q:=Q₀) (v:=V) (M:=M) (gamma:=γ) (R:=R₀)
    x aN Q₀n MN γN Rne γ0 line e i m me m0 (z0 q) vO pO' positive
  have bd : rationalOdd (b*V)=rationalOdd (b*P/Q₀)+γ*M*R₀/g*ext A.P := by
    have eq := congrArg ext b₀
    simp only [map_mul,map_add,map_div₀,←rationalOdd_extend] at eq
    rw [mul_div_assoc b P Q₀]
    simpa only [b,V,P,Q₀,γ,M,R₀,g,map_add,map_mul,map_div₀] using eq
  have pay := alpha_middle_payer_order x bN Q₀n MN gn γN Rne ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me pO' bD
  have factor : α+h=2*ord x f₁+ord x yf := by
    rw [me] at abO
    unfold α h
    linarith only [abO]
  have k0 : 2*((m+1)/2)-2*i≤ord x (ext (nativeDeterminantValue p q r))-4*c := by
    change 2*((m+1)/2)-2*i+4*c≤ord x (ext (nativeDeterminantValue p q r)) at kC
    linarith only [kC]
  have i0 : 0 ≤ i := by
    change 0 ≤ squarePolarAllowance D x
    rcases site with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> rw [h] <;> decide
  have ul : max 0 (-ord x (ext (nativeShiftedQuotient s q r)))≤max 0 (2*m-ord x Q₀)+2*i :=
    max_le (add_nonneg (le_max_left _ _) (mul_nonneg (by decide) i0)) uC
  have loc₀ : Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4 := A.layer.locator
  have loc₁ : Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4 := B.locator
  have yroot (en : e=1) :
      ord x yf=(if 0<ord x g then 1 else 0) ∧ ord x Y₁=(if 0<ord x G₁ then 1 else 0) :=
    ⟨node_source_order x A.gamma A.gamma_ne A.layer.den A.Y A.G yp
      (fun z => gn (by dsimp only [g]; rw [z,map_zero,map_zero])) loc₀ (me.trans en),
     node_source_order x A.gamma A.gamma_ne B.den _ _ y1p g₁n loc₁ (me.trans en)⟩
  have dc := coprime_orders x (alphaY (C A.eta) B.num B.den) B.den y1p.ne_zero B.den_ne
    (source_coprime_den _ _ _ B.coprime)
  have zunit : 0<ord x zd → ord x Y₁=0 := by
    change ord x Y₁=0 ∨ ord x zd=0 at dc
    intro ht
    exact dc.resolve_right (ne_of_gt ht)
  have wOrder : ord x (ext A.P)=ord x f₂+2*ord x WP := by
    have e : ext A.P=f₂*WP^2 := by simpa only [f₂,WP,map_mul,map_pow] using congrArg ext (A.cross_eq B)
    rw [e,ord_mul x f₂n (pow_ne_zero _ WPn),ord_pow x WPn] <;> rfl
  let yd := ext (planeMap A.layer.den)
  have ydN : yd≠0 := (_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
  have cross : g*zd=γ*WP+G₁*yd := by
    have h := congrArg ext (congrArg planeMap (A.cross_locator B))
    simp only [map_add,map_mul] at h
    change γ*WP=g*zd+G₁*yd at h
    linear_combination -h-G₁*yd*CharTwo.two_eq_zero (R:=G)
  have tr : min (ord x WP) (ord x G₁+ord x yd)≤ord x g+ord x zd := by
    have nz : γ*WP+G₁*yd≠0 := fun z => mul_ne_zero gn zdN (cross.trans z)
    have h := min_le_ord_add x (mul_ne_zero γN WPn) (mul_ne_zero G₁n ydN) nz
    rwa [←cross,ord_mul x γN WPn,ord_mul x G₁n ydN,ord_mul x gn zdN,γ0,zero_add] at h
  have separate (neq : 4*ord x R₀≠e+4*ord x T₀) :
      -piBound≤4*ord x R₀ ∧ -piBound≤e+4*ord x T₀ := by
    have a₀ : ord x (R₀^4)=4*ord x R₀ := by rw [ord_pow x Rne] <;> rfl
    have b₀ : ord x (M*T₀^4)=e+4*ord x T₀ := by
      rw [ord_mul x MN (pow_ne_zero 4 Tne),ord_pow x Tne,me] <;> rfl
    rcases lt_or_gt_of_ne neq with less|more
    · have zz := (ord_add_of_lt x (pow_ne_zero 4 Rne) (mul_ne_zero MN (pow_ne_zero 4 Tne)) (by rw [a₀,b₀]; exact less)).2
      change ord x W=ord x (R₀^4) at zz
      constructor <;> linarith only [Wl,a₀,b₀,zz,less]
    · have zz := (ord_add_of_lt x (mul_ne_zero MN (pow_ne_zero 4 Tne)) (pow_ne_zero 4 Rne) (by rw [a₀,b₀]; exact more)).2
      rw [add_comm] at zz
      change ord x W=ord x (M*T₀^4) at zz
      constructor <;> linarith only [Wl,a₀,b₀,zz,more]
  have Wform : W=γ^4*Y₁*ut^4 := by
    have hh := congrArg ext (congrArg planeMap loc₁)
    simp only [map_mul,map_pow,map_add] at hh
    change M*zd^4=γ^4*Y₁+G₁^4 at hh
    unfold W
    rw [extR,extT]
    linear_combination ut^4*hh+ut^4*G₁^4*CharTwo.two_eq_zero (R:=G)
  have Hval : vH=a*M^3*γ^4*Y₁*ut^4 := by
    have eq : vH/a=M^3*W := by unfold W; rw [Hnorm]; ring
    have e := (div_eq_iff aN).mp eq
    rw [Wform] at e
    linear_combination e
  have minBound (hm : 0<m) :
      min (3*(e-i)) (min (e+2*(e-i)+h-2*m) (α+3*e+ord x Y₁+4*(ord x R₀-ord x G₁)))≤
        α+4*(e-i)-4*m := by
    obtain ⟨vn,vo⟩ := positive hm
    let aa := a*V^4
    let bb := b*V^2
    let cc := a*M^3*γ^4*Y₁*ut^4
    have ac := mul_ne_zero aN (pow_ne_zero 4 vn)
    have bc := mul_ne_zero bN (pow_ne_zero 2 vn)
    have cn := mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero aN (pow_ne_zero 3 MN)) (pow_ne_zero 4 γN)) y1n) (pow_ne_zero 4 un')
    have form : cY=aa+bb+cc := by
      unfold aa bb cc
      linear_combination -Hform+Hval-(a*V^4+b*V^2)*CharTwo.two_eq_zero (R:=G)
    have zz := left_of_three_terms x ac bc cn form (3*(e-i)) cO
    have oa : ord x aa=α+4*(e-i)-4*m := by
      unfold aa
      rw [ord_mul x aN (pow_ne_zero 4 vn),ord_pow x vn,vo]
      unfold α
      ring
    have ob : ord x bb=e+2*(e-i)+h-2*m := by
      unfold bb
      rw [ord_mul x bN (pow_ne_zero 2 vn),ord_pow x vn,vo]
      unfold h
      ring
    have oc : ord x cc=α+3*e+ord x Y₁+4*(ord x R₀-ord x G₁) := by
      unfold cc
      rw [ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero aN (pow_ne_zero 3 MN))
          (pow_ne_zero 4 γN)) y1n) (pow_ne_zero 4 un'),
        ord_mul x (mul_ne_zero (mul_ne_zero aN (pow_ne_zero 3 MN)) (pow_ne_zero 4 γN)) y1n,
        ord_mul x (mul_ne_zero aN (pow_ne_zero 3 MN)) (pow_ne_zero 4 γN),
        ord_mul x aN (pow_ne_zero 3 MN),ord_pow x MN,ord_pow x γN,ord_pow x un',γ0,me,ordR]
      unfold α
      ring
    rwa [oa,ob,oc] at zz
  have powOrd : ord x G₁=(H:ℤ)*ord x (ext (planeMap J)) := by
    have e : G₁=(ext (planeMap J))^H := by
      simpa only [G₁,map_pow] using congrArg ext (congrArg planeMap power)
    rw [e,ord_pow x ((_root_.map_ne_zero ext).mpr (nz _ Jn))]
  have res := alpha_small_credit6435 (ord x f₁) (ord x g) α h (ord x yf) m
    (ord x (ext (nativeDeterminantValue p q r))-4*c) (ord x (ext A.P))
    (max 0 (-ord x (ext (nativeShiftedQuotient s q r)))) (ord x R₀) (ord x T₀)
    (ord x Q₀) (ord x G₁) (ord x Y₁) (ord x f₂) (ord x WP) (ord x zd) (ord x yd)
    i e H (ord x (ext (planeMap J)))
    ⟨site,a0,(A.factor_orders bn x).1,bh,factor,qOrd,m0,mθ,k0,ul,bo _ y1p,z0 _, 
      coprime_orders x _ _ g₁n B.den_ne (A.second_G_reduced B),f₂Ord,zunit,polar.2,z0 _,wOrder,pay,
      z0 _,tr,companion,yroot,separate,minBound⟩ (cast_small_power H Hcase) powOrd
    (orderOneCredit D x) (one_allowance6430 D x)
    (one_determinant6430 s p q r qn p2 q2 r2 R T norm x y e m me m0 mθ positive)
    (A.cross_order_nonnegative bn x Pn)
  dsimp only at res ⊢
  linarith only [res]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaSmallNative6407

-- Source unit AlphaSmall46.lean
section UnitOfAlphaSmall46
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open AlphaTerminalLog6430 B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => algebraMap K L
local notation "ext" => (extend jK)

private theorem nz46 (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private noncomputable def supportSmall46 (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem sum_extended46 (u : E) (un : u≠0) (sites : Finset L) (h : supportSmall46 (ext u)⊆sites) :
    (∑ x∈sites,ord x (ext u))=spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

/-- The extra triple credit comes from summing the signed losses, including
the orders at zeroes of the shifted quotient. -/
private theorem smallTriple46 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hv : kind.threeCredit=1)
    (c : ℤ) (hc : 0 ≤ c) (cg : n.secondNumerator-4 ≤ c) :
    2*n.shiftedLoss ≤ 2*n.determinant + n.crossOrder + n.secondCoefficient+c-10 := by
  let r := 2*n.terminalDenominator+n.finalSource
  let w := n.secondNumerator-n.firstDirection
  obtain ⟨hr, _, hk, _, _, _, _, _, hv1, _⟩ := wall1_basic pr
  obtain ⟨hi, ha, hW, _, heff⟩ := hv1 hv
  have loss : n.shiftedLoss=2*w-r := by
    have := pr.loss
    have ph := pr.phi_eq
    dsimp only [r,w]; omega
  have dr : n.crossOrder + n.secondCoefficient = r-n.finalSource := by
    have := pr.cross_formula
    have d := pr.D_eq
    dsimp only [r]; omega
  have de := pr.det_eq
  have e := pr.second_source_simple
  have rg : 2 ≤ r := by
    by_cases hz : n.secondNumerator=0
    · have h := wall1_caseA_bounds pr hz
      dsimp only [r]
      omega
    have hp : 0<n.secondNumerator := by have := pr.second_numerator_nonneg; omega
    by_cases hlt : n.crossPolynomial<n.secondNumerator
    · exact (wall1_caseB_lt pr hp hlt).2.2.2.2 hv
    · have := (wall1_caseB_ge pr hp (le_of_not_gt hlt)).2.1
      dsimp only [r]; omega
  by_cases hw : w ≤ r
  · have re : 2 ≤ r-n.finalSource := by dsimp only [r] at rg ⊢; omega
    dsimp only [w] at hw loss
    omega
  have hp : 0<n.secondNumerator := by
    by_contra h
    have hh := pr.second_numerator_nonneg
    have h₀ := wall1_caseA_bounds pr (by omega)
    dsimp only [w] at hw
    omega
  have cp : n.crossPolynomial<n.secondNumerator := by
    by_contra h
    have hh := (wall1_caseB_ge pr hp (le_of_not_gt h)).2.2
    dsimp only [w,r] at hw
    omega
  obtain ⟨hf, hθ, _, _, _⟩ := wall1_caseB_lt pr hp cp
  have hs : n.shiftedRoot=r-w := by
    have := pr.w_eq
    have ph := pr.phi_eq
    dsimp only [r,w]; omega
  have hpol : n.polarOrder=1+2*n.secondNumerator-2*w := by
    have := pr.polar_eq
    dsimp only [w]; omega
  have hmain : w = 2*n.secondNumerator+1-r := by
    have := pr.polar_triangle
    have ht := pr.shift_triangle
    omega
  have hcap : w+4≤2*r := by
    have := pr.shift_cap
    change n.wronskianOrder=r at hθ
    omega
  change w+4≤2*n.determinantRoot at hW
  omega

theorem native_alpha_small_power_place46 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φzero : A.secondPhi B=0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (data : A.TerminalData B r) (input : NativeInputs A r)
    (J : K[X]) (Jn : J≠0) (H : ℕ) (Hcase : H=1 ∨ H=2 ∨ H=4)
    (power : A.secondG B=J^H) (x : L) :
    let nr := ord x (ext (planeMap J))
    2* (-ord x (ext (nativeShiftedQuotient s q r)))≤
      2*ord x (ext (nativeDeterminantValue p q r))+ord x (ext A.P)+ord x (ext B.next)+
        (H:ℤ)*(nr-nr%2)+10*squarePolarAllowance D x-10*alphaThreeCredit D x-
        2*orderOneCredit D x := by
  intro nr
  have h := native_alpha_small_power_place A B p0 bn qn r p2 q2 r2 Rn Tn Φzero norm width cap
    primitive J Jn H Hcase power x
  dsimp only at h
  by_cases hv : alphaThreeCredit D x = 1
  · obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D input.cap x
    obtain ⟨m, pr⟩ := data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atSite
    obtain ⟨_, ai, av⟩ := atSite.site_values
    let n := data.pointNumbers x m
    change TerminalPointRows kind n at pr
    have hi : squarePolarAllowance D x = 0 := by
      rw [ai]; rw [av] at hv
      exact ((wall1_basic pr).2.2.2.2.2.2.2.2.1 hv).1
    have hb : orderOneCredit D x = 0 := by
      have := one_le_allowance (D:=D) x
      have bn' : 0≤orderOneCredit D x := by unfold orderOneCredit; split <;> decide
      omega
    have hn : n.secondNumerator=(H:ℤ)*nr := by
      change ord x (ext (planeMap (A.secondG B)))=_
      rw [power,map_pow,map_pow,ord_pow x ((_root_.map_ne_zero ext).mpr (nz46 _ Jn))]
    have hc : 0≤(H:ℤ)*(nr-nr%2) ∧ n.secondNumerator-4≤(H:ℤ)*(nr-nr%2) := by
      have np := pr.second_numerator_nonneg
      rcases Hcase with he|he|he <;> rw [he] at hn ⊢ <;> norm_num at hn ⊢ <;> omega
    rw [hi,hb,hv]
    rw [av] at hv
    simp only [mul_zero,add_zero,sub_zero,mul_one]
    exact smallTriple46 pr hv _ hc.1 hc.2
  have hz : alphaThreeCredit D x=0 := by unfold alphaThreeCredit at hv ⊢; by_cases hv' : x ∈ alphaThreeSites D <;> simp [hv'] at hv ⊢
  rw [hz] at h ⊢
  dsimp only [nr]
  omega

/-- Actual finite-pole bound in the three lower terminal power cases.
All signed contributions are summed on a common complete support. -/
theorem native_alpha_small_power_finite46 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φzero : A.secondPhi B=0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (data : A.TerminalData B r) (input : NativeInputs A r)
    (j : ℕ) (js : j≤2) (a e : K[X]) (an : a≠0) (en : e≠0) (df : (a*e).derivative≠0)
    (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j)) :
    8*(-spatialDegree (nativeShiftedQuotient s q r)) +
      ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) ≤
      2*(4*spatialDegree (nativeDeterminantValue p q r)+2*spatialDegree A.P+
        spatialDegree A.layer.next+20*((D.n0+D.n1:ℕ):ℤ)-4*(D.n1:ℤ)-20*(D.n3:ℤ))+4*(B.den.natDegree:ℤ) := by
  let u := nativeShiftedQuotient s q r
  let k := nativeDeterminantValue p q r
  let f₂ := B.next
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  let poleSites := supportSmall46 (ext u)
  let sites := ((supportSmall46 (ext k)∪supportSmall46 (ext A.P))∪(supportSmall46 (ext f₂)∪poleSites))∪(alphaThreeSites D∪orderOneSites D)
  have zp : poleSites⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left
  have sk : supportSmall46 (ext k)⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have sp : supportSmall46 (ext A.P)⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have sf : supportSmall46 (ext f₂)⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left
  have st : alphaThreeSites D⊆sites := Finset.subset_union_left.trans Finset.subset_union_right
  have so : orderOneSites D⊆sites := Finset.subset_union_right.trans Finset.subset_union_right
  have kn := native_determinant_nonzero s p q r p2 q2 r2
  have pn := A.cross_ne_of_secondPhi_zero B Φzero (A.phi_ne r p0 p2 q2 r2 normal)
  have hc : (2:ℕ)^j=1 ∨ (2:ℕ)^j=2 ∨ (2:ℕ)^j=4 := by interval_cases j <;> decide
  have sum := Finset.sum_le_sum (s:=sites) (fun x _ =>
    native_alpha_small_power_place46 A B p0 bn qn r p2 q2 r2 Rn Tn Φzero normal width cap primitive data input a an _ hc gd x)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum] at sum
  have h3sum : ∑ i ∈ sites, alphaThreeCredit D i = (D.n3 : ℤ) := by
    unfold alphaThreeCredit
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr st, alphaThreeSites_card D cap]
  rw [sum_extended46 u un sites zp,sum_extended46 k kn sites sk,sum_extended46 A.P pn sites sp,
    sum_extended46 f₂ B.next_ne sites sf,h3sum,sum_one_credit D sites so] at sum
  have ep := B6430Wall1Hasse2.second_ratio_even_root_cap_tight A B j a e an en df gd ed sites
  have em : 4*((2^j:ℕ):ℤ)*(∑ x∈sites,
      (ord x (ext (planeMap a))-ord x (ext (planeMap a))%2))≤4*(B.den.natDegree:ℤ)+
        (alphaY (C A.eta) B.num B.den).natDegree := by
    simpa only [extended_polynomial_order, terminalDerivativeCharge, ← Finset.mul_sum, mul_assoc] using ep
  rw [Finset.sum_sub_distrib] at em
  have low := sum_allowance_le D sites
  have deg := A.second_layer_degree_eq B
  change spatialDegree A.layer.next=2*spatialDegree f₂+_ at deg
  linarith only [sum,em,low,deg]

/-- The form of the terminal bound used by the rational projection. -/
theorem native_alpha_small_power_degree46 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φzero : A.secondPhi B=0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (data : A.TerminalData B r) (input : NativeInputs A r)
    (j : ℕ) (js : j≤2) (a e : K[X]) (an : a≠0) (en : e≠0) (df : (a*e).derivative≠0)
    (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j)) :
    8*(1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))-
       spatialDegree (planeMap q*nativeShiftedQuotient s q r)) +
      ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) ≤
      2*(4*spatialDegree (nativeDeterminantValue p q r)+2*spatialDegree A.P+
        spatialDegree A.layer.next+20*((D.n0+D.n1:ℕ):ℤ)-4*(D.n1:ℤ)-20*(D.n3:ℤ))+4*(B.den.natDegree:ℤ) := by
  have places := native_alpha_small_power_finite46 A B p0 bn qn r p2 q2 r2 Rn Tn Φzero normal width
    cap primitive data input j js a e an en df gd ed
  let u := nativeShiftedQuotient s q r
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have on : rationalOdd (nativeBetaCoefficient D)≠0 := by
    rw [A.layer.odd_eq]
    exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (nz46 _ A.layer.den_ne))
  rw [spatialDegree_mul (nz46 _ qn) un,spatialDegree_algebraMap,
    native_nonsquare_q_degree bn q qn q2 width on]
  change 8*(1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))-
    (1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))+spatialDegree u))+((alphaY (C A.eta) B.num B.den).natDegree : ℤ)≤_
  linarith only [places]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfAlphaSmall46

-- Source unit AlphaTerminalLog6430.lean
section UnitOfAlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem wall1_complement (data : A.TerminalData B r) (input : NativeInputs A r)
    (j : ℕ) (j4 : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J*e).derivative ≠ 0)
    (gPow : A.secondG B = J^(2^j)) (dPow : B.den = e^(2^j))
    (f : EL) (hf : rho data = f^(2^(j-2))) :
    let x := terminalCoordinates A B r
    (wall1RowI x ∧ wall1Correction x ∧ lossE x ∧ WallRows_x45 (B6407LowTangent.nativeDegreeOne D) x) ∨ wall1RowII x ∨ (wall1RowIII x ∧ lossEven72 x ∧ wall1Correction x) := by
  obtain ⟨C₄, cp, rp⟩ := rho_power_normalized data j j4 e dPow f hf
  obtain ⟨p0, bn, qn, p2, q2, r2, Tn, norm, width, cap, primitive⟩ := input
  have hw := native_terminal_wall1_complete_global_6436 data p0 bn qn p2 q2 r2 Tn norm width
    cap primitive j j4 J e Jn en df gPow dPow C₄ f cp rp
  let x := terminalCoordinates A B r
  dsimp only at hw
  push_cast at hw
  rw [denominator_coordinate (A := A) (B := B) (r := r),
    source_coordinate (A := A) (B := B) (r := r),
    u_coordinate (A := A) (B := B) (r := r)] at hw
  change (Wall1RowI_x34 x ∧ WallRows_x45 (B6407LowTangent.nativeDegreeOne D) x) ∨ Wall1RowII_x34 x ∨ (Wall1RowIII_x38 x ∧ Wall1RowLossEven72_x x ∧ Wall1RowMass_x35 x) at hw
  have qeq : qDegree x-524288 = (x 18-x 19)/2 := by unfold qDegree; ring
  change (wall1RowI x ∧ wall1Correction x ∧ lossE x ∧ WallRows_x45 (B6407LowTangent.nativeDegreeOne D) x) ∨ wall1RowII x ∨ (wall1RowIII x ∧ lossEven72 x ∧ wall1Correction x)
  rcases hw with ⟨hI, ar⟩ | hII | ⟨hIII, h72, mass⟩
  · left
    unfold Wall1RowI_x34 Wall1RowI6434 at hI
    obtain ⟨hI, cor⟩ := hI
    refine ⟨?_, ?_, ?_, ar⟩
    · unfold Wall1PoleRow6435 at hI
      unfold wall1RowI uDegree yDegree
      rw [qeq]
      linarith only [hI]
    · unfold wall1Correction qDegree uDegree yDegree
      linarith only [cor]
    · exact native_terminal_lossE_global_6430 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
        j j4 J e Jn en df gPow dPow C₄ f cp rp
  · right
    left
    unfold Wall1RowII_x34 Wall1RowII6434 at hII
    unfold wall1RowII uDegree yDegree
    rw [qeq]
    linarith only [hII]
  · right
    right
    unfold Wall1RowIII_x38 Wall1RowIII6438 at hIII
    unfold Wall1RowLossEven72_x Wall1RowLossEven72_6430 at h72
    unfold wall1RowIII lossEven72 uDegree yDegree
    rw [qeq]
    exact ⟨by linarith only [hIII], by linarith only [h72], mass⟩

/-- The native terminal case yields one of the 64.46 leading objectives at the exact maximal level. -/
theorem terminal_leading_objective (input : NativeInputs A r) (zero : A.secondPhi B = 0)
    (short39 : 1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ)) ≤ 299175000+1195*(D.n3:ℤ))
    (tight42 : 1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ)) ≤ 300175000+1142*(D.n3:ℤ)) :
    terminalPrices (terminalCoordinates A B r)
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) := by
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299175000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 300175000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have finish := complementary_cut (count := B6407LowTangent.nativeDegreeOne D) rows hz hshort htight
  obtain ⟨j, J, e, _, Jn, en, _, gPow, dPow, df⟩ := A.second_exact_level B input.bn input.width
  by_cases small : j ≤ 2
  · apply finish
    left
    have hm := native_alpha_small_power_degree46 A B input.p0 input.bn input.qn r input.p2 input.q2 input.r2
      data.R_ne input.Tn zero input.norm input.width input.cap input.primitive data input j small J e Jn en df gPow dPow
    have hs := Int.cast_le (R := ℚ).mpr hm
    push_cast at hs
    rw [denominator_coordinate (A := A) (B := B) (r := r), source_coordinate (A := A) (B := B) (r := r)] at hs
    unfold smallRow
    unfold yDegree at hs
    simp only [terminalCoordinates] at hs ⊢
    linarith only [hs]
  have j3 : 3 ≤ j := by omega
  rcases rho_power_split data j j3 with ⟨eq, f, hf⟩ | ⟨j4, f, hf⟩ | ⟨l, hl, f, fd, hf⟩
  · subst j
    apply finish
    right
    right
    right
    right
    exact ⟨fourth_three_global data input J e Jn en df gPow dPow f hf,
      fourth_three_correction data input J e Jn en df gPow dPow f hf,
      native_terminal_tsA_global_6430 data input.p0 input.bn input.qn input.p2 input.q2 input.r2
        input.Tn input.norm input.width input.cap input.primitive J e Jn en df gPow dPow⟩
  · rcases wall1_complement data input j j4 J e Jn en df gPow dPow f hf with h | h | h
    · exact finish (Or.inr (Or.inl h))
    · exact finish (Or.inr (Or.inr (Or.inl h)))
    · exact finish (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact derivative_cut rows hz hshort htight (derivative_global data input j l j3 hl J e Jn en gPow dPow df f fd hf)

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfAlphaTerminalLog6430

-- Source unit CrossObjective6430.lean
section UnitOfCrossObjective6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

def CrossObjective6430 (D : KerD45Data) : Prop :=
  (283936*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2501795*(D.n0:ℤ)+1250810*(D.n1:ℤ)-
      1061750*(D.n3:ℤ)-56231*((denominator (D.gj 2)).natDegree:ℤ) ∨
  280716*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2486880*(D.n0:ℤ)+1243338*(D.n1:ℤ)-
      1104114*(D.n3:ℤ)-63521*((denominator (D.gj 2)).natDegree:ℤ) ∨
  273225*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2367093*(D.n0:ℤ)+1183417*(D.n1:ℤ)-
      1140892*(D.n3:ℤ)-90690*((denominator (D.gj 2)).natDegree:ℤ)+113*(B6407H16Total.nativeExceptional D:ℤ) ∨
  275559*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2418971*(D.n0:ℤ)+1209370*(D.n1:ℤ)-
      1148532*(D.n3:ℤ)-81618*((denominator (D.gj 2)).natDegree:ℤ)+124*(B6407H16Total.nativeExceptional D:ℤ) ∨
  283121*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2539678*(D.n0:ℤ)+1269753*(D.n1:ℤ)-
      1128014*(D.n3:ℤ)-60067*((denominator (D.gj 2)).natDegree:ℤ)+153*(B6407H16Total.nativeExceptional D:ℤ) ∨
  278468*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2468949*(D.n0:ℤ)+1234372*(D.n1:ℤ)-
      1135797*(D.n3:ℤ)-71136*((denominator (D.gj 2)).natDegree:ℤ)+140*(B6407H16Total.nativeExceptional D:ℤ) ∨
  283953*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2548252*(D.n0:ℤ)+1274035*(D.n1:ℤ)-
      1122040*(D.n3:ℤ)-57958*((denominator (D.gj 2)).natDegree:ℤ)+167*(B6407H16Total.nativeExceptional D:ℤ) ∨
  280229*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2500940*(D.n0:ℤ)+1250356*(D.n1:ℤ)-
      1150088*(D.n3:ℤ)-67482*((denominator (D.gj 2)).natDegree:ℤ)+26486*(B6407H16Total.nativeExceptional D:ℤ))

/-- The interpolation plans charge the same reduced denominator. -/
theorem second_objective_6430 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (input : NativeInputs A r)
    (On : rationalOdd (nativeBetaCoefficient D) ≠ 0)
    (gate : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+(D.n3:ℤ))
    (short39 : 1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ)) ≤ 299175000+1195*(D.n3:ℤ))
    (tight42 : 1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ)) ≤ 300175000+1142*(D.n3:ℤ)) :
    CrossObjective6430 D := by
  by_cases h : A.secondPhi B = 0
  · have obj := terminal_leading_objective input h short39 tight42
    unfold terminalPrices directObjective leadingObjective at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right; left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
  · exact native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B h input.width gate short39 input.cap input.primitive

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfCrossObjective6430
