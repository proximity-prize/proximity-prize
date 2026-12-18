import ProximityPrize.SubmissionBinaryLower.EvenCollection49
import ProximityPrize.SubmissionBinaryLower.Sum53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
def EvenProof53 (x:ℕ→ℚ) (z db dt back δ:ℚ):Prop:=
 ∃P:ℤ, Point39.Levels53 P ∧ 128≤P ∧
  Point39.Witness53 .even P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z)
theorem evenNative53 (data : A.TerminalData B r) (input : NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:TSupport51 data cut pole T₀)
  (j:ℕ) (level:4≤j) (large:128≤((2^j:ℕ):ℤ))
  (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J*e).derivative ≠ 0)
  (gPow : A.secondG B = J^(2^j)) (dPow : B.den = e^(2^j))
  (hpower : EvenPowers47 data j)
  : EvenProof53 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (rebate49 D cut pole) T₀.natDegree := by
 let H := ((2^j:ℕ):ℤ)
 let g := ext (planeMap (A.secondG B))
 let rv := ext R
 let k := ext A.terminalK
 let d := ext (A.terminalD B)
 let y := ext (A.terminalY B)
 let lead := planeMap (D.gj 2)
 let db:=ext (planeMap cut)
 let dt:=ext (planeMap pole)
 let ds:=ext (planeMap T₀)
 let sites : Finset L := ((
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (alphaThreeSites D ∪ orderOneSites D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset) ∪ terminalSupport db) ∪ (terminalSupport dt ∪ terminalSupport ds)
 let joint:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites
 have num43 : 2^j * J.natDegree = 524288+B.den.natDegree := by
  have d := (A.second_G_degree B input.bn input.width).2
  rw [gPow,natDegree_pow] at d
  exact d
 have sds : terminalSupport ds ⊆ sites := by intro x hx;simp [sites,hx]
 have dgds : spatialDegree ds = T₀.natDegree := by rw [spatialDegree_extend jK _ (plane_ne tn)]; exact spatialDegree_algebraMap _
 have sdb : terminalSupport db ⊆ sites := by intro x hx;simp [sites,hx]
 have sdt : terminalSupport dt ⊆ sites := by intro x hx;simp [sites,hx]
 have dgdb : spatialDegree db = cut.natDegree := by rw [spatialDegree_extend jK _ (plane_ne cn)]; exact spatialDegree_algebraMap _
 have dgdt : spatialDegree dt = pole.natDegree := by rw [spatialDegree_extend jK _ (plane_ne pn)]; exact spatialDegree_algebraMap _
 have sg : terminalSupport g ⊆ sites := by intro x hx; simp [sites, hx]
 have sr : terminalSupport rv ⊆ sites := by intro x hx; simp [sites, hx]
 have sk : terminalSupport k ⊆ sites := by intro x hx; simp [sites, hx]
 have sd : terminalSupport d ⊆ sites := by intro x hx; simp [sites, hx]
 have sy : terminalSupport y ⊆ sites := by intro x hx; simp [sites, hx]
 have sv : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
 have sb : orderOneSites D ⊆ sites := by intro x hx; simp [sites, hx]
 have sa : terminalSupport (ext lead) ⊆ sites := by intro x hx; simp [sites, hx]
 let odd (x : L) := ord x (ext lead)%2
 have osum : (∑ x∈sites,odd x)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) := by
  have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites (by intro x hx;simp [sites,hx])
  rw [h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [odd,lead]
  rw [extended_polynomial_order]; omega
 have asum : (∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ) := by
  rw [terminal_sum_degree (ext lead) sites sa, spatialDegree_extend jK lead (plane_ne D.g2_ne_zero)]
  exact spatialDegree_algebraMap _
 have bd:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by exact_mod_cast refund49_sum D cut pole sites
 have low:=sum_allowance_le D sites
 have charge:=second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=wall1_global_degrees data input.bn input.qn input.q2 input.width
 obtain ⟨mn,dz,dy,dc⟩:=sourceParts53 A B input.bn input.width j J e gPow dPow sites
 have caps:=B6444Jet.joint53 A B j J e Jn en gPow dPow num43 sites
 have levels:=(Point39.choose53 j H rfl (by exact le_trans (by decide: (32:ℤ)≤128) large)).1
 let U:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have later (P:ℤ) (d':Point39.Line53) (lev:Point39.Level53 P H)
   (eligible:Point39.Eligible53 .even P d') (x:L) (_:x∈sites):
   0≤d'.val (ord x k-2*ord x db-ord x dt) (2*ord x d+ord x y-ord x db-ord x dt-ord x ds)
    (ord x y) (ord x g-ord x rv+ord x db-ord x ds) (ord x (ext lead)-odd x) (ord x g)
    (terminalDerivativeCharge j J x) (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x)
    (refund49 D cut pole x:ℤ) (2*ord x ds) 0 0 0 0 (if 0<ord x g then ord x y else 0):=by
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D input.cap x
  obtain ⟨m, pr⟩ := data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_, ai, av⟩ := atSite.site_values
  let n := data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg := terminal_power_order j J Jn x
  have hz := terminal_power_order j e en x
  dsimp only at hg hz
  rw [← gPow] at hg
  rw [← dPow] at hz
  have hGdiv : H ∣ n.secondNumerator := Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv : H ∣ n.secondDenominator := Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc : terminalDerivativeCharge j J x = n.secondNumerator - H * ((n.secondNumerator/H)%2) := by
   change terminalDerivativeCharge j J x =
    ord x (ext (planeMap (A.secondG B))) - H * (ord x (ext (planeMap (A.secondG B))) / H % 2)
   have hd' : ((2^j:ℕ):ℤ) ∣ ord x (ext (planeMap (A.secondG B))) := hGdiv
   dsimp only [H]
   rw [hg.2.2.1, mul_sub, Int.mul_ediv_cancel' hd']
  have km : H ∣ 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)) := by
   have h := hpower x m pr
   dsimp only at h
   rw [show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)) =
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  rw [ai,av]
  have bcz : kind=.zero → orderOneCredit D x=0 := by intro h;subst kind;exact zero_site47 atSite
  obtain ⟨hh,h16,_,_⟩:=H_properties j level
  have one:=one_le_allowance (D:=D) x
  rw [ai] at one
  have one0:0≤orderOneCredit D x:=by unfold orderOneCredit;split <;> decide
  have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.cap input.primitive x
  rw [ai,av] at hs
  have direct:=data.direct53 input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite cut pole pr
  have ticket:=data.ticket53 input.p2 input.q2 input.r2 cut pole x atSite pr input.bn direct
  have valid:=eligible.2.2.2
  rw [ite_eq_left rfl] at valid
  obtain ⟨an,dz',_,good⟩:=valid
  have val:=(moved x m kind atSite pr).even53 pr one0 one bcz hs (Int.natCast_nonneg _) ticket
   hh h16 hGdiv hc km an dz' lev good
  simp only [Point39.Line53.atSite,Point39.Line53.val,dz',zero_mul] at val ⊢
  exact val
 have claim:=Point39.aggregate53 (m:=.even) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=((D.gj 2).natDegree:ℤ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ))
  (S:=0) (x:=0) («L»:=0) caps (by positivity) mn charge (by simp;positivity) dz dy dc
  (dvd_zero _) hk low bd (Or.inr rfl) (by simp [Point39.Fee53]) (by
   intro P d' lev eligible
   have valid:=eligible.2.2.2
   rw [ite_eq_left rfl] at valid
   have total:=Finset.sum_nonneg (later P d' lev eligible)
   have zero:=valid.2.1
   simp only [Point39.Line53.val,zero,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree g sites sg,terminal_sum_degree rv sites sr,terminal_sum_degree k sites sk,
    terminal_sum_degree d sites sd,terminal_sum_degree y sites sy,sum_three_credit D input.cap sites sv,
    sum_one_credit D sites sb,osum,asum,terminal_sum_degree db sites sdb,terminal_sum_degree dt sites sdt,
    terminal_sum_degree ds sites sds,dgdb,dgdt,dgds,Finset.sum_const_zero] at total ⊢
   rw [hg,hy,hr,hd] at total
   exact total)
 refine ⟨min H 2048,levels,le_min large (by decide),?_⟩
 unfold U at claim
 push_cast at claim
 rw [denominator_coordinate (A := A) (B := B) (r := r),
  source_coordinate (A := A) (B := B) (r := r),
  u_coordinate (A := A) (B := B) (r := r)] at claim
 simp only [terminalCoordinates] at claim ⊢
 push_cast
 exact claim
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
