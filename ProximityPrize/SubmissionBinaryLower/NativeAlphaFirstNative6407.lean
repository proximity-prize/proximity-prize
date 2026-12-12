import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstSites6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDeep6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstPlaneOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstScalar6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaLatticeScalar6415
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open B6407ExteriorNative ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3400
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

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

private theorem lattice_node_source_order (x : L) (γ : K) (γn : γ≠0) (d source G₀ : K[X])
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
    (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr (fun eq => Mn (by rw [eq,map_zero])))).mp (by omega)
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

/-- The actual signed first-discriminant order inequality. Each original
three-site supplies twenty units through its translated Wronskians. -/
theorem native_first_discriminant_place {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Cn : A.discriminant≠0) (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    -5*ord x (ext (nativeShiftedQuotient s q r)) ≤ 
      5*ord x (ext (nativeDeterminantValue p q r))+4*ord x (ext A.P)+
        2*ord x (ext A.discriminant)+ord x (ext A.layer.next)+
        23*squarePolarAllowance D x-21*alphaThreeCredit D x ∧
    -ord x (ext (nativeShiftedQuotient s q r)) ≤ ord x (ext (nativeDeterminantValue p q r))+
      3*ord x (ext A.discriminant)+7*squarePolarAllowance D x-4*alphaThreeCredit D x ∧
    -5*ord x (ext (nativeShiftedQuotient s q r)) ≤ 5*ord x (ext (nativeDeterminantValue p q r))+
      4*ord x (ext A.P)+3*ord x (ext A.discriminant)+23*squarePolarAllowance D x-24*alphaThreeCredit D x := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let M := ext (planeMap Ndom)
  let v := ext (planeValue s)
  let P₀ := ext (planeMap p)
  let Q₀ := ext (planeMap q)
  let B₀ := ext (planeMap r)
  let P := ext A.P
  let Q := ext A.Q
  let C₀ := ext A.discriminant
  let f₁ := ext A.layer.next
  let g := ext (planeMap A.G)
  let γ := ext (planeMap (C A.gamma))
  let k := ext (nativeDeterminantValue p q r)
  let u := ext (nativeShiftedQuotient s q r)
  let r₀ := ext R
  let Y₀ := ext (planeMap A.Y)
  let i₀ := squarePolarAllowance D x
  let c₀ := alphaThreeCredit D x
  have aN : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bN : b≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have mN : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have qN : Q₀≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have kN : k≠0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
  have uN : u≠0 := (_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
  have fN : f₁≠0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
  have γN : γ≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
  have γ0 : ord x γ=0 := extended_constant_order x _
  have qeq : Q₀=f₁*g^2 := by
    have h : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
    simpa only [Q₀,f₁,g,map_mul,map_pow] using congrArg ext h
  have gN : g≠0 := fun z => qN (by rw [qeq,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  have θ := congrArg (ord x) qeq
  rw [ord_mul x fN (pow_ne_zero _ gN),ord_pow x gN] at θ
  change ord x Q₀=ord x f₁+2*ord x g at θ
  have Ysep : A.Y.Separable := alphaY_separable A.layer.coprime
  have YN : Y₀≠0 := (_root_.map_ne_zero ext).mpr (nz _ Ysep.ne_zero)
  have Yhi : ord x Y₀ ≤ 1 := by
    dsimp only [Y₀]
    rw [extended_polynomial_order]
    exact_mod_cast rootMultiplicity_le_one_of_separable (Ysep.map (f:=jK)) x
  have ab : a*b=M*(f₁^2*Y₀) := by
    have aa : planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*nativeBetaCoefficient D := by
      unfold nativeBetaCoefficient
      rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn,map_mul]
    rw [A.layer.factor] at aa
    have h : planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*(A.layer.next^2*planeMap A.Y) := aa
    simpa only [a,b,M,f₁,Y₀,map_mul,map_pow] using congrArg ext h
  have abOrd := congrArg (ord x) ab
  rw [ord_mul x aN bN,ord_mul x mN (mul_ne_zero (pow_ne_zero _ fN) YN),
    ord_mul x (pow_ne_zero _ fN) YN,ord_pow x fN] at abOrd
  change ord x a+ord x b=ord x M+(2*ord x f₁+ord x Y₀) at abOrd
  have det : M^2*k=P₀^2+Q₀*B₀ := by
    have h : (planeMap Ndom)^2*nativeDeterminantValue p q r=(planeMap p)^2+planeMap q*planeMap r := by
      unfold nativeDeterminantValue
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,k,P₀,Q₀,B₀,map_mul,map_pow,map_add] using congrArg ext h
  have quo : M^2*u=B₀+Q₀*v^2 := by
    have h : (planeMap Ndom)^2*nativeShiftedQuotient s q r=planeMap r+planeMap q*(planeValue s)^2 := by
      unfold nativeShiftedQuotient
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,u,B₀,Q₀,v,map_mul,map_pow,map_add] using congrArg ext h
  have poll (p : K[X]) : 0 ≤ ord x (ext (planeMap p)) := by rw [extended_polynomial_order]; positivity
  have a0 : 0 ≤ ord x a := poll _
  have b0 : 0 ≤ ord x b := poll _
  have g0 : 0 ≤ ord x g := poll _
  have Ylo : 0 ≤ ord x Y₀ := poll _
  have pc : 0 ≤ ord x P := A.cross_order_nonnegative bn x (A.P_ne_of_discriminant_ne Cn)
  have fo : -i₀ ≤ ord x f₁ := (A.factor_orders bn x).1
  obtain ⟨pn,Qn,yp,yq,cp,cq⟩ := A.discriminant_payer_orders Cn x
  let shiftedV (y : K) := ext (planeValue s+planeMap (C y))
  let shiftedP (y : K) := ext (planeMap (p+q*C y))
  let shiftedR (y : K) := ext (planeMap (r+q*(C y)^2))
  change -5*ord x u ≤ 5*ord x k+4*ord x P+2*ord x C₀+ord x f₁+23*i₀-21*c₀ ∧
      -ord x u ≤ ord x k+3*ord x C₀+7*i₀-4*c₀ ∧
      -5*ord x u ≤ 5*ord x k+4*ord x P+3*ord x C₀+23*i₀-24*c₀
  have row (e m : ℤ) (y : K) (me : ord x M=e) (ed : e=0 ∨ e=1) (sh : i₀ ≤ e) (site : i₀=0 ∨ i₀=1)
      (bH : -i₀ ≤ ord x b-e)
      (m0 : 0 ≤ m) (mC : m ≤ 2*ord x Q₀) (kC : 2*((m+1)/2)-2*i₀+4*c₀ ≤ ord x k)
      (uC : -ord x u ≤ max 0 (2*m-ord x Q₀)+2*i₀)
      (deep : ord x Q₀ < m → shiftedV y≠0 ∧ ord x (shiftedV y)=e-i₀-m ∧
        (shiftedP y=0 ∨ (m+1)/2+(e-i₀) ≤ ord x (shiftedP y)))
      (ad : rationalDerivative (a*shiftedV y)=0 ∨ 0 ≤ ord x (rationalDerivative (a*shiftedV y)))
      (bd : rationalDerivative (b*shiftedV y)=0 ∨ 2*(e-i₀) ≤ ord x (rationalDerivative (b*shiftedV y)))
      (h3 : c₀=0 ∨ (c₀=1 ∧ i₀=0 ∧ ord x a=1 ∧ 2 ≤ ord x b-e ∧ (ord x Q₀ < m → m+4 ≤ 2*ord x Q₀))) :
      -5*ord x u ≤ 5*ord x k+4*ord x P+2*ord x C₀+ord x f₁+23*i₀-21*c₀ ∧
      -ord x u ≤ ord x k+3*ord x C₀+7*i₀-4*c₀ ∧
      -5*ord x u ≤ 5*ord x k+4*ord x P+3*ord x C₀+23*i₀-24*c₀ := by
    let h := ord x b-e
    have ha : ord x a+h=2*ord x f₁+ord x Y₀ := by
      unfold h
      rw [me] at abOrd
      linarith only [abOrd]
    have payoff (hh : ord x f₁+2*ord x g < m) :
        ord x f₁+2*ord x g-m-i₀-ord x a=2*ord x r₀ ∧
        ord x g-i₀-ord x r₀-(max 0 (ord x f₁+2*ord x g-(m+1)/2-h-i₀)+1)/2 ≤ ord x P ∧
        ord x f₁+ord x g-ord x a-ord x r₀-
          (max 0 (ord x f₁+2*ord x g-(m+1)/2-ord x a)+1)/2 ≤ ord x Q := by
      obtain ⟨vn,vo,py⟩ := deep (by rw [θ]; exact hh)
      obtain ⟨L₀,B₀,A₀⟩ := A.shifted_odd_plane_equations qn y
      have L₁ : Q₀*shiftedV y+shiftedP y=M*a*(γ*r₀)^2 := by
        simpa only [Q₀,shiftedV,shiftedP,M,a,γ,r₀,map_mul,map_add,map_pow] using congrArg ext L₀
      have B₁ : rationalOdd (b*shiftedV y)=rationalOdd (b*shiftedP y/Q₀)+γ*M*r₀/g*P := by
        have H := congrArg ext B₀
        simp only [map_add,map_mul,map_div₀,←rationalOdd_extend] at H
        rw [mul_div_assoc b (shiftedP y) Q₀]
        simpa only [b,shiftedV,shiftedP,Q₀,γ,M,r₀,g,P,map_add,map_mul,map_div₀] using H
      have A₁ : rationalOdd (a*shiftedV y)=rationalOdd (a*shiftedP y/Q₀)+γ*a*r₀/(f₁*g)*Q := by
        have H := congrArg ext A₀
        simp only [map_add,map_mul,map_div₀,←rationalOdd_extend] at H
        rw [mul_div_assoc a (shiftedP y) Q₀]
        simpa only [a,shiftedV,shiftedP,Q₀,γ,r₀,f₁,g,Q,map_add,map_mul,map_div₀] using H
      have pay := alpha_deep_payer_orders (a:=a) (b:=b) (p:=shiftedP y) (q:=Q₀)
        (v:=shiftedV y) (M:=M) (g:=g) (R:=r₀) (gamma:=γ) (f:=f₁) (P:=P) (Q:=Q)
        x aN bN qN vn mN gN γN fN pn Qn
        γ0 L₁ B₁ A₁ e i₀ m me sh m0 vo (by rw [θ]; exact hh) py bd ad
      rw [θ] at pay
      exact ⟨pay.1.symm,pay.2.1,pay.2.2⟩
    have Plo : (ord x f₁+ord x Y₀)/2 ≤ ord x P := by
      have iden : P=rationalOdd (f₁*Y₀) := by
        simp only [P,NativeAlphaData.P,←rationalOdd_extend,map_mul,f₁,Y₀]
      rw [iden]
      have nn : rationalOdd (f₁*Y₀)≠0 := iden ▸ pn
      apply alpha_odd_order_of_lower x (f₁*Y₀) _ _ nn
      rw [ord_mul x fN YN]
    have node (en : e=1) : ord x Y₀=(if 0<ord x g then 1 else 0) :=
      lattice_node_source_order x A.gamma A.gamma_ne A.layer.den A.Y A.G Ysep
        (fun z => gN (by dsimp only [g]; rw [z,map_zero,map_zero])) A.layer.locator (me.trans en)
    have active (dd : ord x f₁+2*ord x g<m) :
        ((ord x a+e-i₀-m)%2=1 → 1≤ord x a+e-i₀-m) ∧
        ((h+2*e-i₀-m)%2=1 → 2*(e-i₀)+1≤h+2*e-i₀-m) := by
      have ⟨vn,vo,_⟩ := deep (θ ▸ dd)
      have der (w : G) (wn : w≠0) (B : ℤ) (reg : rationalDerivative (w*shiftedV y)=0 ∨ B≤ord x (rationalDerivative (w*shiftedV y)))
          (odd : (ord x w+e-i₀-m)%2=1) : B+1≤ord x w+e-i₀-m := by
        have ordW : ord x (w*shiftedV y)=ord x w+e-i₀-m := by rw [ord_mul x wn vn,vo]; ring
        obtain ⟨dn,eq⟩ := rational_derivative_odd_order x (mul_ne_zero wn vn) (ordW ▸ odd)
        have bound := reg.resolve_left dn
        rw [eq,ordW] at bound
        linarith only [bound]
      have aa := der a aN 0 ad
      have bb := der b bN (2*(e-i₀)) bd
      have be : ord x b+e-i₀-m=h+2*e-i₀-m := by dsimp only [h]; ring
      rw [be] at bb
      exact ⟨aa,bb⟩
    have sites : (e=0 ∧ i₀=0) ∨ (e=1 ∧ i₀=0) ∨ (e=1 ∧ i₀=1) := by clear * - site ed sh; omega
    have three' : c₀=0 ∨ (c₀=1 ∧ i₀=0 ∧ ord x a=1 ∧ 2≤h ∧ 1≤ord x f₁) := by
      rcases h3 with hz | ⟨hz,iz,az,bz,_⟩
      · exact Or.inl hz
      · exact Or.inr ⟨hz,iz,az,bz,by clear * - ha az bz Yhi; dsimp only [h] at ha; omega⟩
    have extra (dd : ord x f₁+2*ord x g<m) : m+4*c₀≤2*(ord x f₁+2*ord x g) := by
      rcases h3 with hz | ⟨hz,_,_,_,hd4⟩
      · rw [hz,mul_zero,add_zero,←θ]; exact mC
      · rw [hz,mul_one,←θ]; exact hd4 (θ ▸ dd)
    have lattice := alpha_first_lattice6415 i₀ (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
      (ord x k) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀) e c₀ sites three'
      ⟨fo,g0,a0,bH,ha,Ylo,Yhi⟩ node
      ⟨m0,by simpa only [←θ] using mC,kC,by simpa only [←θ] using uC⟩ extra
      ⟨pc,Plo,yp,yq,cp,cq⟩ (fun dd => ⟨(payoff dd).1,(payoff dd).2.1,(payoff dd).2.2,(active dd).1,(active dd).2⟩)
    refine ⟨?_,by simpa only [mul_neg,neg_mul] using lattice⟩
    rcases h3 with hc0 | ⟨hc1,hi0,ha1,hb2,hdeep4⟩
    · have lo : -5*ord x u ≤ 5*(ord x k-4*c₀)+4*ord x P+2*ord x C₀+ord x f₁+23*i₀ := by
        have hC : 2*((m+1)/2)-2*i₀ ≤ ord x k-4*c₀ := by linarith only [kC]
        rw [θ] at mC uC
        have H := alpha_first_discriminant_scalar i₀ (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
          (ord x k-4*c₀) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀)
          site ⟨fo,g0,a0,bH,ha,Ylo,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ payoff
        linarith only [H]
      rw [hc0] at lo ⊢
      linarith only [lo]
    · have fo1 : 1 ≤ ord x f₁ := by omega
      have hC : 2*((m+1)/2) ≤ ord x k-4 := by rw [hi0,hc1] at kC; linarith only [kC]
      have uC' : -ord x u ≤ max 0 (2*m-(ord x f₁+2*ord x g)) := by rw [hi0,θ] at uC; linarith only [uC]
      rw [θ] at mC hdeep4
      have payoff' (hh : ord x f₁+2*ord x g < m) :
          ord x f₁+2*ord x g-m-ord x a=2*ord x r₀ ∧
          ord x g-ord x r₀-(max 0 (ord x f₁+2*ord x g-(m+1)/2-h)+1)/2 ≤ ord x P ∧
          ord x f₁+ord x g-ord x a-ord x r₀-
            (max 0 (ord x f₁+2*ord x g-(m+1)/2-ord x a)+1)/2 ≤ ord x Q := by
        have p := payoff hh
        rw [hi0] at p
        simpa only [sub_zero] using p
      have H := alpha_first_discriminant_scalar_three (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
        (ord x k-4) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀)
        ⟨fo1,g0,ha1,hb2,ha,Ylo,Yhi⟩ ⟨m0,mC,hC,uC',hdeep4⟩ ⟨pc,yp,yq,cp,cq⟩ payoff'
      rw [hi0,hc1]
      linarith only [H]
  have off (e : ℤ) (me : ord x M=e) (low : i₀=e) (site : e=0 ∨ e=1) (credit : c₀=0) :
      -5*ord x u ≤ 5*ord x k+4*ord x P+2*ord x C₀+ord x f₁+23*i₀-21*c₀ ∧
      -ord x u ≤ ord x k+3*ord x C₀+7*i₀-4*c₀ ∧
      -5*ord x u ≤ 5*ord x k+4*ord x P+3*ord x C₀+23*i₀-24*c₀ := by
    have Pv : 0 ≤ ord x (P₀^2*v) := polynomial_product_regular s 2 0 p p2 x
    have Qv : 0 ≤ ord x (Q₀^2*v) := polynomial_product_regular s 2 1 q q2 x
    have Bv : 0 ≤ ord x (B₀^2*v) := polynomial_product_regular s 1 0 r r2 x
    obtain ⟨m,m0,mC,kC,uC,deep⟩ := alpha_plane_off_high (p:=P₀) (q:=Q₀) (r:=B₀) (V:=v)
      (M:=M) (k:=k) (U:=u) x qN mN kN uN det quo e me (poll _) (poll _) (poll _) Pv Qv Bv
    have ad := coefficient_derivative_regular s 2 x
    have bd := coefficient_derivative_regular s 1 x
    have kC' : 2*((m+1)/2)-2*i₀+4*c₀ ≤ ord x k := by
      rw [low,credit]
      simpa using kC
    have uC' : -ord x u ≤ max 0 (2*m-ord x Q₀)+2*i₀ := by
      rw [low]
      exact uC
    have deep' : ord x Q₀ < m → shiftedV 0≠0 ∧ ord x (shiftedV 0)=e-i₀-m ∧
        (shiftedP 0=0 ∨ (m+1)/2+(e-i₀) ≤ ord x (shiftedP 0)) := by
      rw [low,sub_self]
      simpa only [shiftedV,shiftedP,C_0,map_zero,mul_zero,add_zero,zero_sub] using deep
    have ad' : rationalDerivative (a*shiftedV 0)=0 ∨ 0 ≤ ord x (rationalDerivative (a*shiftedV 0)) := by
      right
      simpa only [shiftedV,C_0,map_zero,add_zero] using ad
    have bd' : rationalDerivative (b*shiftedV 0)=0 ∨ 2*(e-i₀) ≤ ord x (rationalDerivative (b*shiftedV 0)) := by
      right
      rw [low,sub_self,mul_zero]
      simpa only [shiftedV,C_0,map_zero,add_zero] using bd
    exact row e m 0 me site (by rw [low]) (by rw [low]; exact site) (by rw [low]; linarith only [b0])
      m0 mC kC' uC' deep' ad' bd' (Or.inl credit)
  by_cases loc : ∃ j : I, x=jK (BinaryIRSProfile.domain j)
  · obtain ⟨j,ix⟩ := loc
    have me : ord x M=1 := square_polar_order_locator x ⟨j,ix⟩
    have cr := alphaThreeCredit_at D j x ix
    by_cases hi : 2 ≤ D.k j
    · have low : i₀=0 := by
        unfold i₀ squarePolarAllowance
        apply if_neg
        intro hx
        obtain ⟨i,mi,h⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain i)=x at h
        have ij := BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
        have bad := (Finset.mem_filter.mp mi).2
        rw [ij] at bad
        omega
      let y := D.y j
      let yy := ext (planeMap (C y))
      have vY : shiftedV y=v+yy := by simp only [shiftedV,v,yy,map_add]
      have pY : shiftedP y=P₀+Q₀*yy := by simp only [shiftedP,P₀,Q₀,yy,map_add,map_mul]
      have rY : shiftedR y=B₀+Q₀*yy^2 := by simp only [shiftedR,B₀,Q₀,yy,map_add,map_mul,map_pow]
      obtain ⟨_,e₂,e₃⟩ := translated_sums Q₀ P₀ B₀ v yy
      have dY : M^2*k=(shiftedP y)^2+Q₀*shiftedR y := by rw [pY,rY,e₂]; exact det
      have uY : M^2*u=shiftedR y+Q₀*(shiftedV y)^2 := by rw [vY,rY,e₃]; exact quo
      have credit : c₀=(if D.k j=3 then 1 else 0) := cr
      have c0 : 0 ≤ c₀ := by rw [credit]; split <;> omega
      have co := alpha_high_contact_extension s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
      have co' : (shiftedP y=0 ∨ 1+2*c₀ ≤ ord x (shiftedP y)) ∧ 2*c₀ ≤ ord x Q₀ ∧
          (shiftedR y=0 ∨ 2+2*c₀ ≤ ord x (shiftedR y)) ∧
          (shiftedV y≠0 → ord x (shiftedV y) ≤ 0 →
            (shiftedP y=0 ∨ 3+4*c₀ ≤ 2*ord x (shiftedP y)+ord x (shiftedV y)) ∧
            1+4*c₀ ≤ 2*ord x Q₀+ord x (shiftedV y) ∧
              (shiftedR y=0 ∨ 5+4*c₀ ≤ 2*ord x (shiftedR y)+ord x (shiftedV y))) := by
        rw [credit]
        exact co
      obtain ⟨pC,qC,rC,mix⟩ := co'
      obtain ⟨m,m0,mC,kC,uC,deep⟩ := alpha_plane_high (p:=shiftedP y) (q:=Q₀)
        (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
        x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
      have b1 : 1 ≤ ord x b := by
        dsimp only [b]
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        have d := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site j hi)
        omega
      obtain ⟨ad,bd⟩ := native_high_shifted_contacts s j (cap j)
      have ad' : rationalDerivative (a*shiftedV y)=0 ∨ 0 ≤ ord x (rationalDerivative (a*shiftedV y)) := by
        dsimp only [a,shiftedV]
        rw [←map_mul,rationalDerivative_extend,ix]
        exact extended_order_at_least _ _ 0 (ad.imp_right ((by positivity : (0:ℤ) ≤ ↑(2*D.k j-4:ℕ)).trans ·))
      have bd' : rationalDerivative (b*shiftedV y)=0 ∨ 2*(1-i₀) ≤ ord x (rationalDerivative (b*shiftedV y)) := by
        dsimp only [b,shiftedV]
        rw [low,←map_mul,rationalDerivative_extend,ix]
        have d : (2:ℤ) ≤ ↑(2*D.k j-2:ℕ) := by omega
        exact extended_order_at_least _ _ 2 (bd.imp_right (d.trans ·))
      have h3 : c₀=0 ∨ (c₀=1 ∧ i₀=0 ∧ ord x a=1 ∧ 2 ≤ ord x b-1 ∧ (ord x Q₀ < m → m+4 ≤ 2*ord x Q₀)) := by
        by_cases hk3 : D.k j=3
        · right
          have hc1 : c₀=1 := by rw [credit,if_pos hk3]
          have ha1 : ord x a=1 := by
            dsimp only [a]
            rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
            exact_mod_cast (B6407HighThreeProfile.order_three_fibre j hk3 (primitive j)).2.2.2
          have hb3 : 3 ≤ ord x b := by
            dsimp only [b]
            rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
            have hm := (le_rootMultiplicity_iff bn).mpr (B6407HighThreeProfile.native_middle_contact (D:=D) j)
            rw [hk3] at hm
            exact_mod_cast hm
          refine ⟨hc1,low,ha1,by omega,?_⟩
          intro hdeep
          obtain ⟨vn,vo,_⟩ := deep hdeep
          have hq := (mix vn (by omega)).2.1
          rw [hc1,vo] at hq
          omega
        · left
          rw [credit,if_neg hk3]
      exact row 1 m y me (Or.inr rfl) (by rw [low]; omega) (Or.inl low) (by rw [low]; linarith only [b1]) m0 mC
        (by simpa only [low,mul_zero,sub_zero] using kC)
        (by simpa only [low,mul_zero,add_zero] using uC)
        (by simpa only [low,sub_zero] using deep) ad' bd' h3
    · have low : i₀=1 := by
        unfold i₀ squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      have credit : c₀=0 := by rw [show c₀=alphaThreeCredit D x from rfl,cr,if_neg (by omega)]
      exact off 1 me low (Or.inr rfl) credit
  · have me : ord x M=0 := square_polar_order_locator_exterior x loc
    have low : i₀=0 := by
      unfold i₀ squarePolarAllowance
      apply if_neg
      intro h
      obtain ⟨i,_,e⟩ := Finset.mem_map.mp h
      exact loc ⟨i,e.symm⟩
    exact off 0 me low (Or.inl rfl) (alphaThreeCredit_exterior D x loc)

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
