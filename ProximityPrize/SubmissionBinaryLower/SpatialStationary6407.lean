import ProximityPrize.SubmissionBinaryLower.QuarticMinorDensity6407
import ProximityPrize.SubmissionBinaryLower.UniformProtocol6407
import ProximityPrize.SubmissionBinaryLower.P64Frobenius
set_option Elab.async false

-- merged module StationaryQuartic6407
section Merged_StationaryQuartic6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407StationaryQuartic
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open B6407QuarticResidue B6407Density BCHKSSubstitutionVanish

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- All coefficient minors between the seed residue classes are zero. -/
def Stationary {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  ∀ r s : Fin (2*q),minor (2*q) r s (f.F.coeff 1)=0

def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1902 → mixed q f.F<106*q →
    B6407UniformProtocol.Outside f → Stationary f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,G_val f.WF f.k (Az z)<22000) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<density f.k (Az z)) →
      S.card≤q*6000000000000000000

private theorem ark_price {q : ℕ} (hq : q=1 ∨ q=2) :
    max (3804:ℚ) (B6407HybridP64.arklibBoundPowQ q 2 3804)≤(q*6000000000000000000:ℕ) := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem labels_reduction (rest : RemainingLabels) : B6407UniformProtocol.OutsideStrictLabels := by
  intro u₀ u₁ q hq f lo hi seed height outside S P Az deg van many agree bad gap dense
  classical
  by_cases stationary : Stationary f
  · exact rest hq f lo hi seed height outside stationary S P Az deg van many agree bad gap dense
  · unfold Stationary at stationary
    push Not at stationary
    obtain ⟨r,s,ne⟩ := stationary
    let G := minor (2*q) r s (f.F.coeff 1)
    have roots z (hz : z∈S) : triEval G z (P z)=0 := by
      by_contra hne
      have mild := mild_of_nonzero f lo r s z (P z) (Az z) (deg z hz)
        (fun i hi => (agree z hz i).mp hi) hne
      exact (not_le_of_gt (dense z hz)) mild
    have H : ∀ j i,((G.coeff j).coeff i).natDegree≤3804 :=
      minor_seed (2*q) r s (f.F.coeff 1) 1902 (natDegree_Z_le_of_wYZ seed 1)
    have qpos : 1≤q := by clear * - hq; omega
    have found := B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qpos G 2 3804 ne
      (minor_degree _ _ _ _) H S P Az deg roots many
      (fun z hz i hi => (agree z hz i).mp hi) bad
    exact (Nat.cast_le (α:=ℚ)).mp (found.trans (ark_price hq))


end ProximityPrize.SubmissionBinaryLower.B6407StationaryQuartic

end Merged_StationaryQuartic6407

-- merged module SpatialStationary6407
section Merged_SpatialStationary6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SpatialStationary
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6407QuarticResidue B6407Density BCHKSSubstitutionVanish P64LineOrder
open B6407Table4Common (sum_ord_le_natDegree_of_dvd derivative_eq_zero_iff_sq)
open B6402ResidualGap (charge)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

def SpatialStationary {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let h := f.F.coeff 1
  ∀ j, ((h.coeff 4)*(h.coeff j)).derivative=0

noncomputable def testPoly (h : BiPoly (Polynomial K)) : BiPoly (Polynomial K) :=
  C (h.coeff 4)*h

private theorem shape {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    f.F.coeff 1=quartic ((f.F.coeff 1).coeff 4) ((f.F.coeff 1).coeff 2) ((f.F.coeff 1).coeff 0) :=
  even_quartic _ (slope_even f.F f.invariant f.slope.le) f.quartic.le

private theorem eval_quartic (a b c : Polynomial K[X]) (z : K) (P : K[X]) :
    triEval (quartic a b c) z P =
      c.map (evalRingHom z)+b.map (evalRingHom z)*P^2+a.map (evalRingHom z)*P^4 := by
  simp [quartic,quadratic,triEval,specializeZ,add_comm,add_left_comm,add_assoc]

theorem eval_test (h : BiPoly (Polynomial K)) (z : K) (P : K[X]) :
    triEval (testPoly h) z P=(h.coeff 4).map (evalRingHom z)*triEval h z P := by
  simp [testPoly,triEval,specializeZ]

private theorem eval_stationary {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (hs : SpatialStationary f) (z : K) (P : K[X]) :
    (triEval (testPoly (f.F.coeff 1)) z P).derivative=0 := by
  let h := f.F.coeff 1
  let F := evalRingHom z
  have eq : triEval (testPoly h) z P =
      (h.coeff 4*h.coeff 0).map F+(h.coeff 4*h.coeff 2).map F*P^2+
        (h.coeff 4*h.coeff 4).map F*P^4 := by
    rw [eval_test,show triEval h z P=triEval (quartic (h.coeff 4) (h.coeff 2) (h.coeff 0)) z P
      by congr 1; exact shape f,eval_quartic]
    simp only [Polynomial.map_mul]
    ring
  change (triEval (testPoly h) z P).derivative=0
  rw [eq]
  have dv (j : ℕ) : ((h.coeff 4*h.coeff j).map F).derivative=0 := by
    rw [derivative_map,hs j,Polynomial.map_zero]
  have d2 : (P^2).derivative=0 :=
    (derivative_eq_zero_iff_sq _).mpr ⟨P,rfl⟩
  have d4 : (P^4).derivative=0 :=
    (derivative_eq_zero_iff_sq _).mpr ⟨P^2,by ring⟩
  simp only [derivative_add,derivative_mul,dv,d2,d4,zero_add,add_zero,mul_zero,zero_mul]

private theorem degree_test {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (z : K) (P : K[X]) (hp : P.natDegree≤wY) :
    (triEval (testPoly (f.F.coeff 1)) z P).natDegree≤2*f.WF-6*wY+2 := by
  let h := f.F.coeff 1
  let W := f.WF
  have degree (j : ℕ) : (h.coeff j).natDegree≤W-(wY-1+j*wY) := by
    by_cases e : h.coeff j=0
    · simp [e]
    have nz := leadingCoeff_ne_zero.mpr e
    rw [←coeff_natDegree] at nz
    have d := (wdeg_le_iff wY f.WF f.F).mp f.fw.le 1 j _ nz
    dsimp only [W]
    omega
  have dc (j : ℕ) : ((h.coeff j).map (evalRingHom z)).natDegree≤W-(wY-1+j*wY) :=
    natDegree_map_le.trans (degree j)
  have dp (n : ℕ) : (P^n).natDegree≤n*wY :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp)
  have dterm (j : ℕ) : (((h.coeff j).map (evalRingHom z))*P^j).natDegree≤W-(wY-1+j*wY)+j*wY :=
    natDegree_mul_le.trans (Nat.add_le_add (dc j) (dp j))
  have hw : wY=1048575 := rfl
  have hw' : 5242874≤W := lo
  have hdeg : (triEval h z P).natDegree≤W-(wY-1) := by
    rw [show triEval h z P=triEval (quartic (h.coeff 4) (h.coeff 2) (h.coeff 0)) z P
      by congr 1; exact shape f,eval_quartic]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · have e := dc 0; omega
      · have e := dterm 2; omega
    · have e := dterm 4; omega
  change (triEval (testPoly h) z P).natDegree≤2*W-6*wY+2
  rw [eval_test]
  exact natDegree_mul_le.trans ((Nat.add_le_add (dc 4) hdeg).trans (by omega))

private theorem even_order {g : K[X]} (d : g.derivative=0) (ne : g≠0) (x : K) :
    ∃ n, g.rootMultiplicity x=2*n := by
  obtain ⟨p,hp⟩ := (derivative_eq_zero_iff_sq g).mp d
  subst g
  refine ⟨p.rootMultiplicity x,?_⟩
  rw [pow_two,rootMultiplicity_mul (by simpa only [pow_two] using ne)]
  omega

private theorem gap_of_sum (k : I→ℕ) (T : Finset I) (W : ℕ) (cap : ∀ i,k i≤3)
    (lo : 5242874≤W) (hi : W<5872020) (many : A≤T.card)
    (orders : (∑ i∈T,2*k i)≤2*W-6*wY+2) :
    22000≤G_val W k T := by
  have e : (∑ i∈T,(2*k i:ℤ))=(∑ i∈T,charge (k i))+(T.card:ℤ) := by
    have c : (∑ _i∈T,(1:ℤ))=(T.card:ℤ) := by simp
    rw [←c,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold charge
    rw [min_eq_left (cap i)]
    omega
  have hcg : (W:ℤ)-(wY-1:ℕ)-(∑ i∈T,charge (k i))=G_val W k T := by
    have hsum : (∑ i∈T,charge (k i)) =
        (((T.filter fun i => k i = 1).card + 3 * (T.filter fun i => k i = 2).card +
          5 * (T.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
        ((T.filter fun i => k i = 0).card : ℤ) := by
      have term (i : I) : charge (k i) = (if k i = 1 then (1:ℤ) else 0) + (if k i = 2 then 3 else 0) +
          (if 3 ≤ k i then 5 else 0) - (if k i = 0 then 1 else 0) := by
        unfold charge; split_ifs <;> omega
      simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    unfold G_val
    omega
  rw [←hcg]
  have w : wY=1048575 := rfl
  change 1482028≤T.card at many
  have base : 6*wY≤2*W := by omega
  have load := Int.ofNat_le.mpr orders
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_sub base] at load
  rw [e] at load
  norm_num [w] at load ⊢
  omega

/-- Low-gap witnesses are roots of the leading coefficient times the slope quartic when its normalized coefficients are spatially stationary. -/
theorem vanish {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF<5872020) (hs : SpatialStationary f)
    (z : K) (P : K[X]) (T : Finset I) (deg : P.natDegree≤wY) (many : A≤T.card)
    (fit : ∀ i∈T,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (gap : G_val f.WF f.k T<22000) :
    triEval (testPoly (f.F.coeff 1)) z P=0 := by
  classical
  by_contra ne
  let h := f.F.coeff 1
  let g := triEval (testPoly h) z P
  have gn : g≠0 := ne
  have hn : triEval h z P≠0 := by
    intro zero
    apply gn
    change triEval (testPoly h) z P=0
    rw [eval_test,zero,mul_zero]
  have dd := eval_stationary f hs z P
  have cap (i : I) : f.k i≤3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have root (i : I) (hi : i∈T) :
      (X-C (BinaryIRSProfile.domain i))^(2*f.k i)∣g := by
    let x := BinaryIRSProfile.domain i
    let y := B6407HybridP64.linePow u₀ u₁ q i
    have ord := (biOrdGE_sf0_sf1_of_twOrdGE (by decide : 0<wY) x y f.fc (f.ord i)).2
    rw [←f.eq] at ord
    have ord' : P64LineOrder.OrdGE h x y (2*f.k i-1) := ord
    have agree : P.eval x=y.eval z := by simpa only [y,B6407HybridP64.eval_linePow] using fit i hi
    have localH := le_rootMultiplicity_triEval h x z y P (2*f.k i-1) ord' agree hn
    have localG : (2*f.k i-1)≤g.rootMultiplicity x := by
      apply (le_rootMultiplicity_iff gn).mpr
      change (X-C x)^(2*f.k i-1)∣triEval (testPoly h) z P
      rw [eval_test]
      exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff hn).mp localH) _
    obtain ⟨n,en⟩ := even_order (g:=g) dd gn x
    apply (le_rootMultiplicity_iff gn).mp
    change 2*f.k i≤g.rootMultiplicity x
    rw [en] at localG ⊢
    omega
  have load := (sum_ord_le_natDegree_of_dvd T BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
    g gn (fun i => 2*f.k i) root).trans (degree_test f lo z P deg)
  exact (not_le_of_gt gap) (gap_of_sum f.k T f.WF cap lo hi many load)

end ProximityPrize.SubmissionBinaryLower.B6407SpatialStationary

end Merged_SpatialStationary6407
