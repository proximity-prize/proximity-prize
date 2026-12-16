import ProximityPrize.SubmissionBinaryLower.NativePlaceOddClassify6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.NativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionBaseScalar6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionEvenScalar6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionProductScalar6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionCuts6438
import ProximityPrize.SubmissionBinaryLower.NativeCompanionLogScalar6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionLog6435
import ProximityPrize.SubmissionBinaryLower.NativeCompanionNonzeroScalar6432
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

def routeBounds (t : Route) (k l pole₀ a d o z i b zd v v₂ Ex : ℤ) : Prop :=
  match t with
  | .even =>
      0 ≤ 33*k-l-42*pole₀+8*a+13*d-3*z+105*i+Ex ∧
      0 ≤ 9*k-12*pole₀+2*a+4*d+28*i ∧
      0 ≤ 3*k-4*pole₀+2*a+4*d-4*z+12*i ∧
      0 ≤ 21*k-28*pole₀+10*a+12*d-16*z+76*i+8*Ex
  | .product =>
      0 ≤ 234*k-260*pole₀+72*a+104*d-36*z+780*i-36*b+26*v ∧
      0 ≤ 3*k-2*pole₀+a-z+10*i+v
  | .quotientFlat =>
      0 ≤ 109*k-6*l-146*pole₀+34*a+68*d+9*o-19*z+403*i-40*b+76*zd+38*v ∧
      0 ≤ k-2*pole₀+a+2*d-z+6*i-2*b+4*zd+2*v ∧
      0 ≤ 2*k-8*l+12*pole₀+a+4*d-8*o+z+12*i-4*b+8*zd+4*v
  | .quotientLog =>
      0 ≤ 109*k-6*l-146*pole₀+34*a+68*d+9*o-19*z+403*i-40*b+76*zd+38*v ∧
      0 ≤ k-2*pole₀+a+2*d-z+6*i-2*b+4*zd+2*v ∧
      0 ≤ 14*k-6*l-8*pole₀+3*a+4*d-2*o-z+50*i-4*b+2*v₂
  | .logarithm =>
      0 ≤ k-l+d+5*i-b+zd+v

section
variable {o g a h y m k Q l R T θ g₂ j d pole₀ π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ g₂ j d pole₀ π₀ zd i e

private theorem combine (p : Rows) (bs : 0 ≤ b ∧ b ≤ i)
    (g0 : 0 ≤ g) (gg : g=g₂) (yy : y=j)
    (at_node : e=1 → y=(if 0 < g then 1 else 0) ∧ j=(if 0 < g₂ then 1 else 0))
    (rel : l ≤ 2*pole₀-o) (par : l%2=y) (z0 : 0 ≤ pole₀)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → pole₀=1 → 2 ≤ k)
    (te : T+k+3*i ≥ 0) (lower : l+o+2*min R T ≤ 0)
    (H : ℤ) (hn : 0 ≤ H)
    (Ex : ℤ) (ex : 0 ≤ Ex) (site : e=1 → i=0 → 0<a → 1 ≤ Ex) :
    (0 ≤ 15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b ∧
     0 ≤ 9*k-12*pole₀+2*a+6*d+30*i-2*b) ∧
    ∀ (t : Route) (v v₂ J W : ℤ), 2*J=o-l+2*zd-2*a → 2*W=k+4*H-2*a →
      t.point (g-zd) J W R T (θ+T-a) (θ+R-a-g+zd) v v₂ →
      routeBounds t k l pole₀ a d o (a%2) i b zd v v₂ Ex := by
  refine ⟨⟨rowBase p bs g0 gg yy at_node rel par z0 boost tiny,
           rowAux6436 p bs g0 gg yy at_node rel par z0 boost tiny⟩, ?_⟩
  intro t v v₂ J W je we pt
  cases t with
  | even =>
    have hw : W%2=0 := pt.1
    have even : (k+2*a)%4=0 := by clear * - we hw; omega
    have prior := rowEven p bs g0 gg yy at_node rel par z0 boost tiny even
    have aux := rowAux6438 p g0 gg yy z0 even
    have extra := cutEven38B p g0 gg yy z0 even te
    exact ⟨cutEven37 p bs g0 gg yy at_node rel par z0 boost tiny prior even Ex ex site,
      aux, extra, cutExceptional38 p bs g0 gg yy at_node rel par z0 boost tiny prior even Ex ex site aux extra⟩
  | product =>
    have ke : k%2=0 := by clear * - we; omega
    exact ⟨cutProduct37 p bs g0 gg yy at_node rel par z0 boost tiny ke v pt,
      cutProduct38 p g0 gg yy z0 ke te v pt⟩
  | quotientFlat =>
    have ke : k%2=0 := by clear * - we; omega
    have b1 := rowQuotient p bs g0 gg yy at_node rel par z0 boost tiny ke v pt.1 pt.2.1
    have b2 := cutQuotient37 p bs g0 gg yy at_node rel par z0 boost tiny ke v pt.1 pt.2.1
    have sb := shortBound p bs g0 gg yy at_node rel par z0 boost tiny ke v pt.1 pt.2.1
    have dw_dy : (θ+R-a-g+zd)%2=1 → (k/2-a)-(k/2-a)%2 ≤ θ+R-a-g+zd-1 := by
      intro hy1
      have hw := pt.2.2.2 hy1
      clear * - hw we hn ke
      omega
    have fl := cutQuotient38Flat p bs g0 gg yy at_node rel par z0 boost tiny ke te v
      pt.1 pt.2.1 pt.2.2.1 dw_dy
    exact ⟨by linarith only [b1,b2], sb, fl⟩
  | quotientLog =>
    have ke : k%2=0 := by clear * - we; omega
    have b1 := rowQuotient p bs g0 gg yy at_node rel par z0 boost tiny ke v pt.1 pt.2.1
    have b2 := cutQuotient37 p bs g0 gg yy at_node rel par z0 boost tiny ke v pt.1 pt.2.1
    have sb := shortBound p bs g0 gg yy at_node rel par z0 boost tiny ke v pt.1 pt.2.1
    have ord' : min (k/2-a-(k/2-a)%2) (θ+R-a-g-(θ+R-a-g)%2) - (θ+T-a) ≤ v₂ := by
      have hz := p.denominator
      have h1 : k/2-a-(k/2-a)%2 ≤ W-W%2 := by clear * - we hn ke; omega
      have h2 : θ+R-a-g-(θ+R-a-g)%2 ≤ (θ+R-a-g+zd)-(θ+R-a-g+zd)%2 := by clear * - hz; omega
      exact le_trans (sub_le_sub (min_le_min h1 h2) (le_refl _)) pt.2.2.2
    have lg := Companion35.logarithm p g0 (gg ▸ g0) ke te bs boost (par.trans yy) lower
      pt.1 pt.2.2.1 ord'
    exact ⟨by linarith only [b1,b2], sb, lg⟩
  | logarithm =>
    have dw : W-W%2-J-g+zd ≤ v := by
      have h : W-W%2-J-(g-zd) ≤ v := pt.2.1
      clear * - h
      omega
    exact rowLog p bs g0 gg yy at_node rel par z0 boost tiny v J W H hn je
      (by clear * - we; omega) pt.1 dw pt.2.2

end

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4900

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

attribute [local irreducible] Ndom


noncomputable def exSites37 (D : KerD45Data) : Finset L :=
  (nativeExceptionalTwoSites D).map
    ⟨fun i => jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩

noncomputable def exCredit37 (D : KerD45Data) (x : L) : ℤ :=
  if x∈exSites37 D then 1 else 0

theorem exSum37 (D : KerD45Data) (s : Finset L) :
    (∑ x∈s,exCredit37 D x) ≤ (B6407H16Total.nativeExceptional D:ℤ) := by
  unfold exCredit37
  rw [←Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one]
  have sub : s.filter (·∈exSites37 D) ⊆ exSites37 D := fun _ h => (Finset.mem_filter.mp h).2
  have n := Finset.card_le_card sub
  have sz : (exSites37 D).card = B6407H16Total.nativeExceptional D := by
    unfold exSites37 B6407H16Total.nativeExceptional
    rw [Finset.card_map,nativeExceptionalTwoSites_fibre]
  exact Int.ofNat_le.mpr (le_trans n (le_of_eq sz))

private theorem highRoot37 {D : KerD45Data} (cap : ∀ i,D.k i ≤ 3) (x : L)
    (me : ord x (ext (planeMap Ndom))=1) (ix : squarePolarAllowance D x=0)
    (lead : 0 < ord x (ext (planeMap (D.gj 2)))) :
    1 ≤ exCredit37 D x + alphaThreeCredit D x := by
  have node : ∃ j : I, x=jK (BinaryIRSProfile.domain j) := by
    by_contra h
    have m := square_polar_order_locator_exterior x h
    exact one_ne_zero (me.symm.trans m)
  obtain ⟨j,hj⟩ := node
  have hi : 2 ≤ D.k j := by
    by_contra! h
    have e : x∈squarePolarLowNodes D :=
      Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hj.symm⟩
    rw [squarePolarAllowance,if_pos e] at ix
    exact one_ne_zero ix
  have nz : 0 ≤ exCredit37 D x := by unfold exCredit37; split <;> decide
  rw [alphaThreeCredit_at D j x hj]
  by_cases three : D.k j=3
  · rw [if_pos three]; omega
  have two : D.k j=2 := by have := cap j; omega
  rw [hj,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at lead
  have root : (D.gj 2).eval (BinaryIRSProfile.domain j)=0 :=
    (rootMultiplicity_pos D.g2_ne_zero).mp (by exact_mod_cast lead)
  have ex : x∈exSites37 D := Finset.mem_map.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,root⟩,hj.symm⟩
  rw [exCredit37,if_pos ex,if_neg three]
  decide

theorem site {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φn : A.secondPhi B≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<447200)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    let k := ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
    let l := -ord x (ext (nativeShiftedQuotient s q r))
    let pole₀ := max 0 (-ord x (ext (A.secondPhi B)))
    let i := squarePolarAllowance D x
    let a := ord x (ext (planeMap (D.gj 2)))
    let d := ord x (ext B.next)
    let o := ord x (ext A.layer.next)
    let b := orderOneCredit D x
    let zd := ord x (ext (planeMap B.den))
    let g := ord x (ext (planeMap A.G))
    let θ := ord x (ext (planeMap q))
    (A.P≠0 → 0 ≤ 6*k-4*l-2*pole₀+a+11*d-4*o-a%2+28*i-6*b+3*ord x (ext A.P)) ∧
    (A.P=0 →
      (0 ≤ 15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b ∧
       0 ≤ 9*k-12*pole₀+2*a+6*d+30*i-2*b) ∧
      ∀ (t : Route) (v v₂ J W : ℤ), 2*J=o-l+2*zd-2*a →
        2*W=ord x (ext (nativeDeterminantValue p q r))-2*a →
        t.point (g-zd) J W (ord x (ext R)) (ord x (ext T))
          (θ+ord x (ext T)-a) (θ+ord x (ext R)-a-g+zd) v v₂ →
        routeBounds t k l pole₀ a d o (a%2) i b zd v v₂ (exCredit37 D x+alphaThreeCredit D x)) := by
  obtain ⟨e,m,piBound,data,me,pay,node,boost⟩ := native_alpha_companion_order_rows A B p0 bn qn r p2 q2 r2
    Rn Tn Φn norm width cap primitive x
  have phin := (_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 q2 r2 norm)
  have ueq := congrArg ext (A.shifted_eq r p2 q2 r2 norm)
  rw [map_mul,map_pow] at ueq
  have uord := congrArg (ord x) ueq
  rw [ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 phin),ord_pow x phin] at uord
  have bs := one_allowance6430 D x
  have fact := data.second_factor
  have src := data.second_source
  have g0 : 0 ≤ ord x (ext (planeMap A.G)) := by rw [extended_polynomial_order]; positivity
  have par : (-ord x (ext (nativeShiftedQuotient s q r)))%2 =
      ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))) := by
    clear * - fact src uord
    omega
  refine ⟨?_,?_⟩
  · intro Pn
    have cross := A.cross_eq B
    have Wn : ext (planeMap (A.cross B))≠0 := by
      intro z
      have aux := congrArg ext cross
      simp only [map_mul,map_pow,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at aux
      exact (_root_.map_ne_zero ext).mpr Pn aux
    have order : ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))) := by
      have h := congrArg ext cross
      simp only [map_mul,map_pow] at h
      rw [h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
      rfl
    have pos : 0 ≤ ord x (ext (planeMap (A.cross B))) := by rw [extended_polynomial_order]; positivity
    have g1 : 0 ≤ ord x (ext (planeMap (A.secondG B))) := by
      rw [extended_polynomial_order]; positivity
    exact rowNonzero data bs g0 g1 node par (le_max_left _ _) boost _ _ pos order (pay Pn)
  · intro Pzero
    obtain ⟨u,un,_,_,Gprop,Yprop,phiProp⟩ := A.cross_zero_proportional B Pzero
    have uN := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr un))
    have u0 : ord x (ext (planeMap (C u)))=0 := extended_constant_order x u
    have Gn : ext (planeMap A.G)≠0 := (_root_.map_ne_zero ext).mpr (nz _
      (fun z => qn ((IsFractionRing.injective K[X] E) (by
        have h : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
        rw [h,z,map_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]))))
    have Yn : ext (planeMap A.Y)≠0 := (_root_.map_ne_zero ext).mpr (nz _ (alphaY_separable A.layer.coprime).ne_zero)
    have gEq : ord x (ext (planeMap A.G))=ord x (ext (planeMap (A.secondG B))) := by
      rw [Gprop,map_mul,map_mul,ord_mul x uN Gn,u0,zero_add]
    have yEq : ord x (ext (planeMap A.Y))=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))) := by
      rw [Yprop,map_mul,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ uN) Yn,ord_pow x uN,u0,mul_zero,zero_add]
    have phiEq : ord x (ext (A.secondPhi B))=ord x (ext A.phi) := by
      rw [phiProp,map_mul,ord_mul x uN phin,u0,zero_add]
    have rel : -ord x (ext (nativeShiftedQuotient s q r)) ≤
        2*max 0 (-ord x (ext (A.secondPhi B)))-ord x (ext A.layer.next) := by omega
    have h0 : 0 ≤ alphaThreeCredit D x := by unfold alphaThreeCredit; split <;> decide
    have te : ord x (ext T)+(ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)+
        3*squarePolarAllowance D x ≥ 0 := by
      have low := native_general_T_place_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
      change max 0 (-ord x (ext T))+4*alphaThreeCredit D x ≤
        ord x (ext (nativeDeterminantValue p q r))+3*squarePolarAllowance D x at low
      clear * - low
      omega
    have lower : -ord x (ext (nativeShiftedQuotient s q r))+ord x (ext A.layer.next)+
        2*min (ord x (ext R)) (ord x (ext T)) ≤ 0 := by
      have dn := (_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
      have rn := (_root_.map_ne_zero ext).mpr Rn
      have tn := (_root_.map_ne_zero ext).mpr Tn
      have eq : ext A.phi=ext (planeMap A.layer.den)*ext R+ext (planeMap A.G)*ext T := by
        rw [NativeAlphaData.phi,map_add,map_mul,map_mul]
      have dz0 : 0 ≤ ord x (ext (planeMap A.layer.den)) := by rw [extended_polynomial_order]; positivity
      have h := min_le_ord_add x (mul_ne_zero dn rn) (mul_ne_zero Gn tn)
        (show ext (planeMap A.layer.den)*ext R+ext (planeMap A.G)*ext T≠0 by rwa [←eq])
      rw [←eq,ord_mul x dn rn,ord_mul x Gn tn] at h
      clear * - uord h dz0 g0
      omega
    have comb := combine data bs g0 gEq yEq node rel (par.trans yEq.symm) (le_max_left _ _) boost
      (by
        intro i0 m0 a3 h1 z1
        have f := data.factor
        have so := data.source
        have wr := data.wronskian
        have pol := data.polar_lower
        apply tiny_determinant6430 s p0 p q r qn p2 q2 r2 R T Rn norm primitive x a3 <;> omega)
      te lower
      _ h0 (exCredit37 D x+alphaThreeCredit D x)
      (add_nonneg (by unfold exCredit37; split <;> decide) h0)
      (fun he hi ha => highRoot37 cap x (me.trans he) hi ha)
    refine ⟨comb.1, ?_⟩
    intro t v v₂ J W je we pt
    exact comb.2 t v v₂ J W je (by rw [sub_add_cancel]; exact we) pt

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
