import ProximityPrize.SubmissionBinaryLower.AlphaSmall46
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open AlphaTerminalLog6430 B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
/-- Keeping the order-one credit in the small-power case saves two units there.
The strengthened inequality also charges three additional units at a forced site. -/
private theorem su47 {i b v k r e w g a charge : ℤ}
  (st : AstraLog6430.Site i b v k r e w)
  (an : 0 ≤ a) (gn : 0 ≤ g)
  (level : charge=g-g%2 ∨ charge=g-g%4 ∨ charge=g-g%8)
  (doub : charge=g-g%4 → g%2=0 ∨ charge=g-g%2)
  (quad : charge=g-g%8 → g%4=0 ∨ charge=g-g%2 ∨ (charge=g-g%4 ∧ g%2=0))
  (cases : w ≤ r+i ∨ (w=2*g+a-r ∧ w≤2*r+i ∧
    5*w≤4*g+4*r-2*e+5*i+2)) :
  0 ≤ 5*(a-a%2)+5*r-16*w-e+22*k+44*i-2*b-23*v+5*charge := by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩
 have iu : i≤1 := by omega
 have cn : 0≤charge ∧ charge%2=0 := by
  clear * - level gn
  rcases level with h|h|h <;> omega
 have options : 2*g≤3*charge ∨ g=1 ∨ g=2 ∨ g=4 := by
  clear * - level gn doub quad
  rcases level with h|h|h
  ·omega
  ·rcases doub h with d|d <;> omega
  ·rcases quad h with d|d|⟨d,q⟩ <;> omega
 clear level doub quad
 -- With this bound the only possible deficit is one unit.
 -- Equality would require w to be both even (by 2k) and odd (by r).
 have enough (h:w≤r+2*i+(a-a%2)+charge) :
   0≤5*(a-a%2)+5*r-16*w-e+22*k+44*i-2*b-23*v+5*charge := by
  clear * - cn ii bn vn eu er so h
  by_contra! bad
  have hit : i=0 ∧ e=1 ∧ v=0 ∧ b=0 ∧ w=2*k := by omega
  omega
 rcases cases with lo | ⟨eq,lim,pay⟩
 ·apply enough;clear * - lo an cn ii;omega
 rcases options with hc|h|h|h
 ·apply enough
  have x:3*(w-r-2*i-(a-a%2)-charge)≤1 := by
   have md : 3*(a%2)≤2*a+1 := by clear * - an; omega
   linarith only [md,eq,lim,hc,ii]
  clear * - x;omega
 all_goals
  have small : r≤g ∨ w≤r+2*i+(a-a%2)+charge := by
   clear * - eq an ii cn;omega
  rcases small with sm|done
  ·clear * - h sm ii en eu bi iv bn vn cn er rn so eq lim pay an iu
   subst g
   have lo : 0≤w := by omega
   have up : w ≤ 9 := by omega
   interval_cases r <;> first | omega | interval_cases i <;> first | omega | interval_cases w <;> omega
  ·exact enough done
private theorem s47 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
  (pr : TerminalPointRows kind n)
  (b : ℤ)
  (st : AstraLog6430.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource
   (n.secondNumerator-n.firstDirection))
  (nr H : ℤ) (Hcase : H=1 ∨ H=2 ∨ H=4) (hn : n.secondNumerator=H*nr) :
  8*n.shiftedLoss+3*n.crossOrder+3*n.secondCoefficient+4*n.finalSource+5*(n.leading%2) ≤
   11*n.determinant+44*kind.lowAllowance-2*b-23*kind.threeCredit+5*n.leading+5*(H*(nr-nr%2)) := by
 let r := 2*n.terminalDenominator+n.finalSource
 let w := n.secondNumerator-n.firstDirection
 let i := kind.lowAllowance
 let c := H*(nr-nr%2)
 have hc : (c=n.secondNumerator-n.secondNumerator%2) ∨
   (c=n.secondNumerator-n.secondNumerator%4 ∧ n.secondNumerator%2=0) ∨
   (c=n.secondNumerator-n.secondNumerator%8 ∧ n.secondNumerator%4=0) := by
  unfold c
  clear * - Hcase hn
  rcases Hcase with he|he|he <;> rw [he] at hn ⊢ <;> omega
 have level : c=n.secondNumerator-n.secondNumerator%2 ∨
   c=n.secondNumerator-n.secondNumerator%4 ∨ c=n.secondNumerator-n.secondNumerator%8 := by tauto
 have doub : c=n.secondNumerator-n.secondNumerator%4 →
   n.secondNumerator%2=0 ∨ c=n.secondNumerator-n.secondNumerator%2 := by clear * - hc;omega
 have quad : c=n.secondNumerator-n.secondNumerator%8 →
   n.secondNumerator%4=0 ∨ c=n.secondNumerator-n.secondNumerator%2 ∨
    (c=n.secondNumerator-n.secondNumerator%4 ∧ n.secondNumerator%2=0) := by tauto
 have hr := (wall1_basic pr).1
 have loss : n.shiftedLoss=2*w-r := by
  have := pr.loss
  have ph := pr.phi_eq
  dsimp only [r,w]; clear * - hr this ph;omega
 have id : n.crossOrder+n.secondCoefficient = r-n.finalSource := by
  have := pr.cross_formula
  have h := pr.D_eq
  dsimp only [r]; clear * - this h;omega
 have cases : w≤ r+i ∨ (w=2*n.secondNumerator+n.leading-r ∧ w≤2*r+i ∧
   5*w≤4*n.secondNumerator+4*r-2*n.finalSource+5*i+2) := by
  by_cases hw : w≤ r+i
  ·exact Or.inl hw
  right
  have gp : 0< n.secondNumerator := by
   by_contra! h
   have hh := pr.second_numerator_nonneg
   have := (wall1_caseA_bounds pr (by clear * - h hh;omega)).2.2.2.1
   dsimp only [r,w,i] at hw; clear * - this hw;omega
  have cl : n.crossPolynomial< n.secondNumerator := by
   by_contra! h
   have aux := (wall1_caseB_ge pr gp h).2.2
   have := st.ii
   dsimp only [r,w,i] at hw; clear * - hw this aux;omega
  obtain ⟨gc,qc,rg,_,_⟩ := wall1_caseB_lt pr gp cl
  have sh : n.shiftedRoot=r-w := by
   have := pr.w_eq; have hh := pr.phi_eq
   dsimp only [r,w]; clear * - this hh gc hr;omega
  have equ : w=2*n.secondNumerator+n.leading-r := by
   have hp := pr.polar_eq
   have hh := pr.polar_triangle
   have hq := pr.shift_triangle
   have hk := st.k
   dsimp only [i,w,r] at hw sh ⊢; clear * - hp hh hq hk hw sh;omega
  have qi : 0 ≤ i ∧ i ≤ 1 := by have := st.ii; have hv := st.vn; have hi := st.iv; unfold i; omega
  have bound : w-i≤ n.effectivePole := by
   have hp := pr.shift_cap
   dsimp only [r,w,i] at hw loss qi ⊢; clear * - hp qc hw qi loss rg;omega
  have lim : w≤2*r+i := by
   have := pr.effective_pole_cap
   unfold r at *; clear * - this bound qc;omega
  refine ⟨equ,lim,?_⟩
  have pay := pr.middle_plane
  have hcf := pr.cross_formula
  have hD := pr.D_eq
  have hsf := pr.second_factor
  have hml := pr.middle_lower
  have hcap := pr.effective_pole_cap
  have h4pb : 4*n.middlePayment i ≤ 2*r-n.effectivePole+2 := by
   unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
   dsimp only [i,r] at hml ⊢
   clear * - hcap hml qc;omega
  dsimp only [w,r,i] at pay h4pb bound ⊢
  clear * - pay hcf hD hsf h4pb bound gc;omega
 have h := su47 st pr.leading_nonneg pr.second_numerator_nonneg level doub quad cases
 have det := pr.det_eq
 dsimp only [r,w,c] at id loss h
 clear * - h id det loss;omega
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => algebraMap K L
local notation "ext" => (extend jK)
private theorem nz47 (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
 fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def supportSmall47 (u : G) : Finset L :=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extended47 (u : E) (un : u≠0) (sites : Finset L) (h : supportSmall47 (ext u)⊆sites) :
  (∑ x∈sites,ord x (ext u))=spatialDegree u := by
 rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact spatialDegree_extend jK u un
theorem native_alpha_small_power_degree47 {D : KerD45Data} {s : KerD45Syzygy D}    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
  (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
  (p2 : p^2=(D.gj 2*D.gj 0).derivative)
  (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
  (Rn : R≠0) (Tn : T≠0) (Φzero : A.secondPhi B=0)
  (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<480221)
  (cap : ∀ i,D.k i≤3)
  (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (data : A.TerminalData B r) (input : NativeInputs A r)
  (j : ℕ) (js : j≤2) (a e : K[X]) (an : a≠0) (en : e≠0) (df : (a*e).derivative≠0)
  (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j)) :
  32*(1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))-
    spatialDegree (planeMap q*nativeShiftedQuotient s q r)) +
   12*spatialDegree A.P+16*spatialDegree A.layer.next+
   20*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ≤
   44*spatialDegree (nativeDeterminantValue p q r)+176*((D.n0+D.n1:ℕ):ℤ)-8*(D.n1:ℤ)-92*(D.n3:ℤ)+
   20*((D.gj 2).natDegree:ℤ)+20*(B.den.natDegree:ℤ)+
   5*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+20*spatialDegree B.next := by
 let u := nativeShiftedQuotient s q r
 let k := nativeDeterminantValue p q r
 let f₂ := B.next
 let lead := planeMap (D.gj 2)
 have un := native_shifted_quotient_nonzero s p0 q r q2 r2
 let sites := ((((supportSmall47 (ext k)∪supportSmall47 (ext A.P))∪
  (supportSmall47 (ext f₂)∪supportSmall47 (ext u)))∪(alphaThreeSites D∪orderOneSites D))∪
  (supportSmall47 (ext A.layer.next)∪supportSmall47 (ext lead)))∪((D.gj 2).map jK).roots.toFinset
 have zp : supportSmall47 (ext u)⊆sites := by intro x h; simp [sites,h]
 have sk : supportSmall47 (ext k)⊆sites := by intro x h; simp [sites,h]
 have sp : supportSmall47 (ext A.P)⊆sites := by intro x h; simp [sites,h]
 have sf : supportSmall47 (ext f₂)⊆sites := by intro x h; simp [sites,h]
 have st : alphaThreeSites D⊆sites := by intro x h; simp [sites,h]
 have sc : supportSmall47 (ext A.layer.next)⊆sites := by intro x h; simp [sites,h]
 have sa : supportSmall47 (ext lead)⊆sites := by intro x h; simp [sites,h]
 have kn := native_determinant_nonzero s p q r p2 q2 r2
 have pn := A.cross_ne_of_secondPhi_zero B Φzero (A.phi_ne r p0 p2 q2 r2 normal)
 have hc : ((2^j:ℕ):ℤ)=1 ∨ ((2^j:ℕ):ℤ)=2 ∨ ((2^j:ℕ):ℤ)=4 := by interval_cases j <;> decide
 let odd (x : L) := ord x (ext lead)%2
 have osum : (∑ x∈sites,odd x)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) := by
  have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites Finset.subset_union_right
  rw [h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [odd,lead]
  rw [extended_polynomial_order]; omega
 have asum : (∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ) := by
  have h := sum_extended47 lead (nz47 _ D.g2_ne_zero) sites sa
  dsimp only [lead] at h
  rw [spatialDegree_algebraMap] at h
  exact h
 have point (x : L) (_ : x∈sites) :
    8*(-ord x (ext u))+3*ord x (ext A.P)+4*ord x (ext A.layer.next)+5*odd x ≤
    11*ord x (ext k)+44*squarePolarAllowance D x-2*orderOneCredit D x-23*alphaThreeCredit D x+
    5*ord x (ext lead)+5*(((2^j:ℕ):ℤ)*(ord x (ext (planeMap a))-ord x (ext (planeMap a))%2))+
    5*ord x (ext f₂) := by
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D input.cap x
  obtain ⟨m, pr⟩ := data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_, ai, av⟩ := atSite.site_values
  let n := data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hn : n.secondNumerator=((2^j:ℕ):ℤ)*ord x (ext (planeMap a)) := by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw [gd,map_pow,map_pow,ord_pow x ((_root_.map_ne_zero ext).mpr (nz47 _ an))]
  have h := s47 pr _ (arithmetic_site data input atSite pr) _ _ hc hn
  rw [ai,av]
  change 8*n.shiftedLoss+3*n.crossOrder+4*n.firstCoefficient+5*(n.leading%2) ≤
    11*n.determinant+44*kind.lowAllowance-2*orderOneCredit D x-23*kind.threeCredit+
    5*n.leading+5*(((2^j:ℕ):ℤ)*(ord x (ext (planeMap a))-ord x (ext (planeMap a))%2))+
    5*n.secondCoefficient
  have := pr.second_factor
  clear * - this h;omega
 have sum := Finset.sum_le_sum point
 simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum] at sum
 have h3sum : ∑ i ∈ sites, alphaThreeCredit D i = (D.n3 : ℤ) := by
  unfold alphaThreeCredit
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
   Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr st, alphaThreeSites_card D cap]
 rw [sum_extended47 u un sites zp,sum_extended47 k kn sites sk,sum_extended47 A.P pn sites sp,
  sum_extended47 f₂ B.next_ne sites sf,h3sum,sum_extended47 A.layer.next A.layer.next_ne sites sc,
  osum,asum] at sum
 have ep := B6430Wall1Hasse2.second_ratio_even_root_cap_tight A B j a e an en df gd ed sites
 have em : 4*((2^j:ℕ):ℤ)*(∑ x∈sites,
   (ord x (ext (planeMap a))-ord x (ext (planeMap a))%2))≤4*(B.den.natDegree:ℤ)+
    (alphaY (C A.eta) B.num B.den).natDegree := by
  simpa only [extended_polynomial_order, terminalDerivativeCharge, ← Finset.mul_sum, mul_assoc] using ep
 rw [Finset.sum_sub_distrib] at em
 have sb : orderOneSites D⊆sites := by intro x h; simp [sites,h]
 rw [sum_one_credit D sites sb] at sum
 have low := sum_allowance_le D sites
 have on : rationalOdd (nativeBetaCoefficient D)≠0 := by
  rw [A.layer.odd_eq]
  exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (nz47 _ A.layer.den_ne))
 rw [spatialDegree_mul (nz47 _ qn) un,spatialDegree_algebraMap,
  native_nonsquare_q_degree bn q qn q2 width on]
 dsimp only [u,k,f₂] at sum
 linarith only [sum,low,em]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
