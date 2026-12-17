import ProximityPrize.SubmissionBinaryLower.Local50F
import ProximityPrize.SubmissionBinaryLower.BlockLocal50P
import ProximityPrize.SubmissionBinaryLower.BlockLocal50P
import ProximityPrize.SubmissionBinaryLower.BlockLocal50P
import ProximityPrize.SubmissionBinaryLower.Local49F
import ProximityPrize.SubmissionBinaryLower.Local49R
import ProximityPrize.SubmissionBinaryLower.Local49E
import ProximityPrize.SubmissionBinaryLower.Local49Q
import ProximityPrize.SubmissionBinaryLower.Local48F
import ProximityPrize.SubmissionBinaryLower.Local48R
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.Local47R
import ProximityPrize.SubmissionBinaryLower.Local47F
import ProximityPrize.SubmissionBinaryLower.Local47T
import ProximityPrize.SubmissionBinaryLower.Local47P
import ProximityPrize.SubmissionBinaryLower.Local47E1
import ProximityPrize.SubmissionBinaryLower.Local47E2
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossZero41
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossZero41
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossZero41
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossZero41
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossZero41
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNativeBudgets6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNonzeroScalar6432
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNonzeroScalar6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNonzeroScalar6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNonzeroScalar6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNonzeroScalar6432
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
def score (flag : Bool) (t : Route) (k l pole₀ a d o z i b zd v Ex rho H : ℤ) : ℤ :=
  match t with
  | .even => if flag then 9*k-l-2*pole₀+3*a+3*d-2*o-z+33*i-5*b+zd+8*v else 9*k-4*pole₀+4*a-2*z+32*i-4*b+8*v+4*Ex
  | .fourth => if flag then 9*k-l-10*pole₀+2*a+4*d-o-3*z+31*i+3*H else 17*k-l-20*pole₀+5*a+10*d-3*o-3*z+56*i-8*b+zd+2*rho+4*H
  | .root41 => if flag then 10*k-2*l-10*pole₀+3*a+6*d-2*o-z+34*i-2*b+4*zd+2*v+H else 2*k-3*pole₀+a+2*d-z+8*i-b+2*zd+v
  | .tilt41 => if flag then 3*k-l-2*pole₀+a+4*d-2*o+9*i+zd else 3*k-l-2*pole₀+a+6*d-3*o+z+10*i-2*b+2*zd
  | .product => if flag then 12*k-l-6*pole₀+4*a-o-z+40*i-3*b+4*v else 6*k+3*a-z+20*i-2*b+4*v
  | .quotient => if flag then k-2*pole₀+a+2*d-z+6*i-2*b+4*zd+2*v else 7*k-4*l-2*pole₀+2*a+4*d-3*o+25*i-3*b+4*zd+2*v
  | .logarithm => k-l+d+5*i-b+zd+v
def bonus43 (flag : Bool) (t : Route) (k l pole₀ a d z i b zd v H rho T : ℤ) : ℤ :=
  match t with
  | .fourth => if flag then 9*k-12*pole₀+2*a+4*d-2*z+30*i+2*H else 10*k-13*pole₀+3*a+4*d-2*z+33*i-4*b+rho+H
  | .root41 => if flag then 3*k-l-3*pole₀+2*a+2*d-3*z+13*i-b+6*zd+3*v else 3*k-5*pole₀+2*a+4*d-2*z+13*i-2*b+7*zd+3*v
  | .product => if flag then 6*k+4*a+2*d-4*z+22*i-2*b+4*v else 9*k-4*pole₀+3*a+2*d-z+30*i-2*b+4*v
  | .tilt41 => if flag then 17*k-6*l+4*a-4*z+58*i+4*zd+8*v+4*T else 10*k-3*l+6*a+2*d-4*z+36*i-13*b+5*zd+8*v+4*rho
  | .even => if flag then 3*k-4*pole₀+2*a+2*d-4*z+12*i else 21*k-20*pole₀+6*a+4*d+68*i-4*b+8*v
  | _ => 0
section
variable {o g a h y m k Q l R T θ g₂ j d pole₀ π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ g₂ j d pole₀ π₀ zd i e
private theorem combine (p : Rows) (bs : 0 ≤ b ∧ b ≤ i)
    (g0 : 0 ≤ g) (gg : g=g₂) (yy : y=j)
    (at_node : e=1 → y=(if 0 < g then 1 else 0) ∧ j=(if 0 < g₂ then 1 else 0))
    (rel : l ≤ 2*pole₀-o) (par : l%2=y) (z0 : 0 ≤ pole₀)
    (boost48 : b=1 → (a=0 ∨ 0< m) → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → pole₀=1 → 2 ≤ k) (H : ℤ) (hn : 0 ≤ H)
    (Ex : ℤ) (ex : 0 ≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex) (tp : 0 ≤ T+k+3*i)
    (ro : -π₀-1+e ≤ 4*R)
    (hc : H+i≤1) (hex : H≤ Ex)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (pole : 0< pole₀ → l=2*pole₀-o) :
    0  ≤  15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b ∧ a%2 ≤ o-d+i ∧
    ∀ (flag : Bool) (t : Route) (v J W : ℤ), 2*J=o-l+2*zd-2*a → 2*W=k+4*H-2*a →
      t.point (g-zd) J W R T v → 0  ≤  score flag t k l pole₀ a d o (a%2) i b zd v Ex R H ∧
      0 ≤ bonus43 flag t k l pole₀ a d (a%2) i b zd v H R T := by
  have boost : b=1 → a=0 → m+1≤ k+2*i := fun h u => boost48 h (.inl u)
  have cheap : a%2 ≤ o-d+i := by
    have hh := p.middle
    have ha := p.leading
    have hf := p.factor
    have ho := p.second_factor
    have hs := p.source
    have hi := p.site
    clear * - hh ha hf ho hs hi yy
    by_cases hz : 0 < a <;> omega
  refine ⟨rowBase p bs g0 gg yy at_node rel par z0 boost tiny, cheap, ?_⟩
  intro flag t v J W je we pt
  constructor
  · cases t with
    | even =>
      obtain ⟨we0,rt,go,ju,U,eq,u⟩ := pt
      have even : (k+2*a)%4=0 := by clear * - we we0; omega
      have prior := rowEven p bs g0 gg yy at_node rel par z0 boost tiny even
      have debt := noDebt40 p g0 gg yy (fun e => (at_node e).1) prior even sharp
      cases flag
      · exact row46E (U:=U) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even eq u
      · exact row50E (U:=U) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even eq u (by clear * - je ju; omega) go
    | fourth =>
      obtain ⟨we0,_,flat,_,go,angle,til⟩ := pt
      have even : (k+2*a)%4=0 := by clear * - we we0; omega
      cases flag
      · exact row50F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
      · exact row49F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
    | root41 =>
      obtain ⟨we0,flat,go,pay⟩ := pt
      have even : (k+2*a)%4=0 := by clear * - we we0; omega
      cases flag
      · exact row48R (H:=H) (Ex:=Ex) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even flat go pay
      · exact row47R p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go pay
    | tilt41 =>
      obtain ⟨we0,flat,go,ξ,ψ,xe,ye,lc,lv⟩ := pt
      have even : (k+2*a)%4=0 := by clear * - we we0; omega
      cases flag
      · exact row50T p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even go
          (row47T (ξ:=ξ) (ψ:=ψ) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - xe we; omega) (by clear * - ye je; omega) lc lv)
      · exact row47T (ξ:=ξ) (ψ:=ψ) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - xe we; omega) (by clear * - ye je; omega) lc lv
    | product =>
      have ke : k%2=0 := by clear * - we; omega
      have prior := cutProduct37 p bs g0 gg yy at_node rel par z0 boost tiny ke v pt
      cases flag
      · exact row50P p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp ke pt
      · exact row47P p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp ke pt
    | quotient =>
      have even : k%2=0 := by clear * - we; omega
      have b1 := rowQuotient p bs g0 gg yy at_node rel par z0 boost tiny even v pt.1 pt.2
      have b2 := cutQuotient37 p bs g0 gg yy at_node rel par z0 boost tiny even v pt.1 pt.2
      cases flag
      · exact row49Q p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even pt.1 pt.2
      · exact shortBound41 p bs g0 gg yy at_node rel par z0 boost tiny even v pt.1 pt.2
    | logarithm =>
      have dw : W-W%2-J-g+zd ≤ v := by
        have h : W-W%2-J-(g-zd) ≤ v := pt.2.1
        clear * - h
        omega
      exact rowLog p bs g0 gg yy at_node rel par z0 boost tiny v J W H hn je
        (by clear * - we; omega) pt.1 dw pt.2.2
  cases t with
  | fourth =>
    obtain ⟨we0,_,flat,_,go,angle,til⟩ := pt
    have even : (k+2*a)%4=0 := by clear * - we we0; omega
    cases flag
    · exact cutC45 p g0 gg yy even (fun e => (at_node e).1) sharp bs boost one flat tp ro H hn hc
        (by clear * - angle we; omega)
    · have c := row46FC p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
      change 0 ≤ 9*k-12*pole₀+2*a+4*d-2*(a%2)+30*i+2*H
      linarith only [c]
  | root41 =>
    obtain ⟨we0,flat,go,pay⟩ := pt
    have even : (k+2*a)%4=0 := by clear * - we we0; omega
    cases flag
    · exact row49R p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go pay
    · exact row46RB p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go pay
  | product =>
    have ke : k%2=0 := by clear * - we; omega
    cases flag
    · exact row46P p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp ke pt
    · exact product45 p yy bs ke (product41 p yy bs ke tp boost (fun e => (at_node e).1) ro pt)
  | even =>
    obtain ⟨we0,rt,go,ju,U,eq,u⟩ := pt
    have even : (k+2*a)%4=0 := by clear * - we we0; omega
    cases flag
    · exact row47E2 (U:=U) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even eq u
    · exact row47E1 (U:=U) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even eq u
  | tilt41 =>
    obtain ⟨we0,flat,go,ξ,ψ,xe,ye,lc,lv⟩ := pt
    have even : (k+2*a)%4=0 := by clear * - we we0; omega
    have hθ := p.wronskian
    cases flag
    · exact row46TB (ξ:=ξ) (ψ:=ψ) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - xe we; omega) (by clear * - ye je; omega) lc lv
    · exact tiltplus45 p yy gg.symm g0 rel par even tp sharp (fun e => (at_node e).1) flat go H ξ ψ hn hc
        (by clear * - xe we; omega) (by clear * - ye je hθ; omega) lc lv
  | _ => exact le_rfl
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
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<473270)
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
    (A.P≠0 → 0 ≤ 6*k-4*l-2*pole₀+a+11*d-4*o-a%2+28*i-6*b+3*ord x (ext A.P)) ∧
    (A.P=0 →
      0 ≤ 15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b ∧ a%2 ≤ o-d+i ∧
      ∀ (flag : Bool) (t : Route) (v J W : ℤ), 2*J=o-l+2*zd-2*a →
        2*W=ord x (ext (nativeDeterminantValue p q r))-2*a →
        t.point (g-zd) J W (ord x (ext R)) (ord x (ext T)) v →
        0 ≤ score flag t k l pole₀ a d o (a%2) i b zd v (exCredit37 D x+alphaThreeCredit D x) (ord x (ext R)) (alphaThreeCredit D x) ∧
        0 ≤ bonus43 flag t k l pole₀ a d (a%2) i b zd v (alphaThreeCredit D x) (ord x (ext R)) (ord x (ext T))) := by
  obtain ⟨e,m,piBound,data,sharp,right41,_,me,pay,node,boost⟩ := native_alpha_companion_order_rows40 A B p0 bn qn r p2 q2 r2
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
    exact rowNonzero data bs g0 g1 node par (le_max_left _ _) (fun b z=>boost b (.inl z)) _ _ pos order (pay Pn)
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
    have comb := combine data bs g0 gEq yEq node rel (par.trans yEq.symm) (le_max_left _ _) boost
      (by
        intro i0 m0 a3 h1 z1
        have f := data.factor
        have so := data.source
        have wr := data.wronskian
        have pol := data.polar_lower
        apply tiny_determinant6430 s p0 p q r qn p2 q2 r2 R T Rn norm primitive x a3 <;> omega)
      _ h0 (exCredit37 D x+alphaThreeCredit D x)
      (add_nonneg (by unfold exCredit37; split <;> decide) h0)
      (fun he hi ha => highRoot37 cap x (me.trans he) hi ha)
      (by clear * - te; omega) right41
      (by
        unfold squarePolarAllowance
        split
        · rename_i low
          obtain ⟨j,hj,hx⟩ := Finset.mem_map.mp low
          have l := (Finset.mem_filter.mp hj).2
          rw [alphaThreeCredit_at D j x hx.symm,if_neg (by omega)]
          decide
        · unfold alphaThreeCredit; split <;> decide)
      (by have z : 0 ≤ exCredit37 D x := by unfold exCredit37; split <;> decide
          exact le_add_of_nonneg_left z)
      (one_regular39 A qn r p2 q2 r2 Rn x) sharp (by intro hp; clear * - phiEq uord hp; omega)
    refine ⟨comb.1, comb.2.1, ?_⟩
    intro flag t v J W je we pt
    exact comb.2.2 flag t v J W je (by rw [sub_add_cancel]; exact we) pt
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
