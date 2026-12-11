import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalCoreOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondQuarticOrder6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDeep6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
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

theorem native_alpha_terminal_shifted_slope_eq {D : KerD45Data} (s : KerD45Syzygy D) (y : K) :
    let v := planeValue s+planeMap (C y)
    (D.f1.map planeMap).eval (planeValue s)=planeMap (D.gj 2)*v^4+
      planeMap (D.gj 1)*v^2+planeMap (D.f1.eval (C y)) := by
  rw [(mapped_native_contact_forms s).1,native_quartic_at_scalar]
  simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
  exact (quartic_translate_unchanged _ _ _ _ _).symm

theorem native_alpha_terminal_plane_orders_credit {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (data : A.TerminalData B r)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    ∃ (y : K) (e m : ℤ),
      let a := ord x (ext (planeMap (D.gj 2)))
      let h := ord x (ext (planeMap (D.gj 1)))-e
      let o := ord x (ext A.layer.next)
      let g := ord x (ext (planeMap A.G))
      let g₁ := ord x (ext (planeMap (A.secondG B)))
      let z := ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
      let y₁ := ord x (ext (planeMap A.Y))
      let i := squarePolarAllowance D x
      let θ := ord x (ext (planeMap q))
      let ρ := ord x (ext R)
      let k := ord x (ext (nativeDeterminantValue p q r))
      let loss := -ord x (ext (nativeShiftedQuotient s q r))
      let piLimit := max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h))
      let V := ext (planeValue s+planeMap (C y))
      let cY := ext (planeMap (D.f1.eval (C y)))
      ((e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1)) ∧
      ord x (ext (planeMap Ndom))=e ∧
      0≤a ∧ -i≤h ∧ -i≤o ∧ a+h=2*o+y₁ ∧ θ=o+2*g ∧
      0≤m ∧ m+4*alphaThreeCredit D x≤2*θ ∧ 2*((m+1)/2)-2*i+4*alphaThreeCredit D x≤k ∧
      loss≤max 0 (2*m-θ)+2*i ∧
      (V=0 ∨ e-i-m≤ord x V) ∧ (0<m→V≠0 ∧ ord x V=e-i-m) ∧
      (cY=0 ∨ 3*(e-i)≤ord x cY) ∧
      (z=0 ∨ z=1) ∧ (y₁=0 ∨ y₁=1) ∧ o=2*ord x (ext B.next)+z ∧
      ((m+1)/2>θ-m → θ-m-i-a=2*ρ) ∧
      min ((m+1)/2) (θ-m)-i≤a+2*ρ ∧
      g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ord x (ext A.P) ∧
      (-piLimit≤ord x (ext R^4+ext (planeMap Ndom)*ext T^4)) ∧
      (-(piLimit+1)≤4*ord x (ext T)) ∧
      (e=1 → y₁=(if 0<g then 1 else 0) ∧ z=(if 0<g₁ then 1 else 0)) := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let Q₀ := ext (planeMap q)
  let M := ext (planeMap Ndom)
  let H := ext ((D.f1.map planeMap).eval (planeValue s))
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
  have yp : A.Y.Separable := alphaY_separable A.layer.coprime
  have y1p : (alphaY (C A.eta) B.num B.den).Separable := alphaY_separable B.coprime
  have yn : yf≠0 := (_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
  have y1n : Y₁≠0 := (_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
  have qR : Q₀=f₁*g^2 := by
    have h : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
    simpa only [Q₀,f₁,g,map_mul,map_pow] using congrArg ext h
  have gn : g≠0 := fun z => Q₀n (by rw [qR,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  have qOrd := congrArg (ord x) qR
  rw [ord_mul x fN (pow_ne_zero _ gn),ord_pow x gn] at qOrd
  change ord x Q₀=ord x f₁+2*ord x g at qOrd
  have q₁R : ext A.Q=f₂*G₁^2 := by
    have h : A.Q=B.next*(planeMap (A.secondG B))^2 := B.wronskian
    simpa only [f₂,G₁,map_mul,map_pow] using congrArg ext h
  have q₁Ord := congrArg (ord x) q₁R
  rw [ord_mul x f₂n (pow_ne_zero _ G₁n),ord_pow x G₁n] at q₁Ord
  change ord x (ext A.Q)=ord x f₂+2*ord x G₁ at q₁Ord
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
  have Hnorm : H/a=M^3*R₀^4+M^4*T₀^4 := by
    simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
  have z0 (p : K[X]) : 0 ≤ ord x (ext (planeMap p)) := by rw [extended_polynomial_order]; positivity
  have aReg : 0 ≤ ord x a := z0 _
  have bo (P : K[X]) (sep : P.Separable) :
      ord x (ext (planeMap P))=0 ∨ ord x (ext (planeMap P))=1 := by
    rw [extended_polynomial_order]
    have h := rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
    omega
  obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩ :=
    native_alpha_shifted_plane_geometry_credit s p0 bn p q r qn p2 q2 r2 cap primitive x
  let V := ext (planeValue s+planeMap (C y))
  let P := ext (planeMap (p+q*C y))
  let cY := ext (planeMap (D.f1.eval (C y)))
  let h := ord x b-e
  let piBound := max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
  have Hform : H=a*V^4+b*V^2+cY := by
    simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (native_alpha_terminal_shifted_slope_eq s y)
  obtain ⟨Wn,Wl,To⟩ := alpha_second_quartic_orders (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
    (M:=M) (R:=R₀) (T:=T₀) x aN bN MN Tne Md Md0 Hnorm Hform e i m me vO cO
  obtain ⟨l₀,b₀,_⟩ := A.shifted_odd_plane_equations qn y
  have line : Q₀*V+P=M*a*(γ*R₀)^2 := by
    simpa only [Q₀,V,P,M,a,γ,R₀,map_add,map_mul,map_pow] using congrArg ext l₀
  have pO' : P=0 ∨ (m+1)/2+(e-i)≤ord x P := by simpa only [add_sub_assoc] using pO
  have polar := alpha_polar_order_rows (a:=a) (p:=P) (q:=Q₀) (v:=V) (M:=M) (gamma:=γ) (R:=R₀)
    x aN Q₀n MN γN Rne γ0 line e i m me m0 (z0 q) vO pO' positive
  have sh : i ≤ e := by
    change (e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1) at site
    rcases site with h|h|h
    · rw [h.1,h.2] <;> decide
    · rw [h.1,h.2] <;> decide
    · rw [h.1,h.2] <;> decide
  have bd : rationalOdd (b*V)=rationalOdd (b*P/Q₀)+γ*M*R₀/g*ext A.P := by
    have e := congrArg ext b₀
    simp only [map_mul,map_add,map_div₀,←rationalOdd_extend] at e
    rw [mul_div_assoc b P Q₀]
    simpa only [b,V,P,Q₀,γ,M,R₀,g,map_add,map_mul,map_div₀] using e
  have payB (Pn : A.P≠0) :=
    alpha_middle_payer_order x bN Q₀n MN gn γN Rne ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
      pO' bD
  have factor : α+h=2*ord x f₁+ord x yf := by
    rw [me] at abO
    unfold α h
    linarith only [abO]
  change 2*((m+1)/2)-2*i+4*alphaThreeCredit D x ≤ ord x (ext (nativeDeterminantValue p q r)) at kC
  have Pn : A.P≠0 := by
    intro z
    have exp := A.cross_eq B
    rw [z] at exp
    exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz _ data.cross_ne)) exp.symm
  have low := (A.factor_orders bn x).1
  refine ⟨y,e,m,site,me,aReg,bh,low,factor,qOrd,m0,mθ,kC,uC,vO,positive,cO,
    bo _ y1p,bo _ yp,f₂Ord,polar.2,polar.1,payB Pn,Wl,To,?_⟩
  intro en
  have order : ord x M=1 := me.trans en
  have loc₀ : Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4 := A.layer.locator
  have loc₁ : Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4 := B.locator
  exact ⟨node_source_order x A.gamma A.gamma_ne A.layer.den A.Y A.G yp
    (fun z => gn (by dsimp only [g]; rw [z,map_zero,map_zero])) loc₀ order,
    node_source_order x A.gamma A.gamma_ne B.den _ _ y1p g₁n loc₁ order⟩

theorem native_alpha_terminal_plane_orders {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (data : A.TerminalData B r)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    ∃ (y : K) (e m : ℤ),
      let a := ord x (ext (planeMap (D.gj 2)))
      let h := ord x (ext (planeMap (D.gj 1)))-e
      let o := ord x (ext A.layer.next)
      let g := ord x (ext (planeMap A.G))
      let g₁ := ord x (ext (planeMap (A.secondG B)))
      let z := ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
      let y₁ := ord x (ext (planeMap A.Y))
      let i := squarePolarAllowance D x
      let θ := ord x (ext (planeMap q))
      let ρ := ord x (ext R)
      let k := ord x (ext (nativeDeterminantValue p q r))
      let loss := -ord x (ext (nativeShiftedQuotient s q r))
      let piLimit := max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h))
      let V := ext (planeValue s+planeMap (C y))
      let cY := ext (planeMap (D.f1.eval (C y)))
      ((e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1)) ∧
      ord x (ext (planeMap Ndom))=e ∧
      0≤a ∧ -i≤h ∧ -i≤o ∧ a+h=2*o+y₁ ∧ θ=o+2*g ∧
      0≤m ∧ m≤2*θ ∧ 2*((m+1)/2)-2*i+4*alphaThreeCredit D x≤k ∧
      loss≤max 0 (2*m-θ)+2*i ∧
      (V=0 ∨ e-i-m≤ord x V) ∧ (0<m→V≠0 ∧ ord x V=e-i-m) ∧
      (cY=0 ∨ 3*(e-i)≤ord x cY) ∧
      (z=0 ∨ z=1) ∧ (y₁=0 ∨ y₁=1) ∧ o=2*ord x (ext B.next)+z ∧
      ((m+1)/2>θ-m → θ-m-i-a=2*ρ) ∧
      min ((m+1)/2) (θ-m)-i≤a+2*ρ ∧
      g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ord x (ext A.P) ∧
      (-piLimit≤ord x (ext R^4+ext (planeMap Ndom)*ext T^4)) ∧
      (-(piLimit+1)≤4*ord x (ext T)) ∧
      (e=1 → y₁=(if 0<g then 1 else 0) ∧ z=(if 0<g₁ then 1 else 0)) := by
  obtain ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,mθ,rest⟩ :=
    native_alpha_terminal_plane_orders_credit A B p0 bn qn r p2 q2 r2 Rn Tn data norm width cap primitive x
  have c0 : 0 ≤ alphaThreeCredit D x := by unfold alphaThreeCredit; split <;> decide
  exact ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,by linarith only [mθ,c0],rest⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
