-- Check the largest proofs in sequence.
import ProximityPrize.SubmissionBinaryLower.GroupOfBetaKernelNativeFrobenius
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstDeep6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalSLowerLocal6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSmallCredit6435
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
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
    (eq : v=a+b+c) (n : ℤ) (vv : v=0 ∨ n≤ ord x v) :
    min n (min (ord x b) (ord x c))≤ ord x a := by
  have same : a=v+(b+c) := by
    rw [eq]
    linear_combination -(b+c)*CharTwo.two_eq_zero (R:=G)
  have nz : v+(b+c)≠0 := fun z => an (same.trans z)
  have tot := general_ord_add_lower x nz vv
    (show b+c=0 ∨ min (ord x b) (ord x c)≤ ord x (b+c) from by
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
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<471100)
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
  have pO' : P=0 ∨ (m+1)/2+(e-i)≤ ord x P := by simpa only [add_sub_assoc] using pO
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
  have k0 : 2*((m+1)/2)-2*i≤ ord x (ext (nativeDeterminantValue p q r))-4*c := by
    change 2*((m+1)/2)-2*i+4*c≤ ord x (ext (nativeDeterminantValue p q r)) at kC
    linarith only [kC]
  have i0 : 0 ≤ i := by
    change 0 ≤ squarePolarAllowance D x
    rcases site with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> rw [h] <;> decide
  have ul : max 0 (-ord x (ext (nativeShiftedQuotient s q r)))≤ max 0 (2*m-ord x Q₀)+2*i :=
    max_le (add_nonneg (le_max_left _ _) (mul_nonneg (by decide) i0)) uC
  have loc₀ : Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4 := A.layer.locator
  have loc₁ : Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4 := B.locator
  have yroot (en : e=1) :
      ord x yf=(if 0< ord x g then 1 else 0) ∧ ord x Y₁=(if 0< ord x G₁ then 1 else 0) :=
    ⟨node_source_order x A.gamma A.gamma_ne A.layer.den A.Y A.G yp
      (fun z => gn (by dsimp only [g]; rw [z,map_zero,map_zero])) loc₀ (me.trans en),
     node_source_order x A.gamma A.gamma_ne B.den _ _ y1p g₁n loc₁ (me.trans en)⟩
  have dc := coprime_orders x (alphaY (C A.eta) B.num B.den) B.den y1p.ne_zero B.den_ne
    (source_coprime_den _ _ _ B.coprime)
  have zunit : 0< ord x zd → ord x Y₁=0 := by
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
  have tr : min (ord x WP) (ord x G₁+ord x yd)≤ ord x g+ord x zd := by
    have nz : γ*WP+G₁*yd≠0 := fun z => mul_ne_zero gn zdN (cross.trans z)
    have h := min_le_ord_add x (mul_ne_zero γN WPn) (mul_ne_zero G₁n ydN) nz
    rwa [←cross,ord_mul x γN WPn,ord_mul x G₁n ydN,ord_mul x gn zdN,γ0,zero_add] at h
  have separate (neq : 4*ord x R₀≠e+4*ord x T₀) :
      -piBound≤4*ord x R₀ ∧ -piBound≤ e+4*ord x T₀ := by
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
  have minBound (hm : 0< m) :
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
