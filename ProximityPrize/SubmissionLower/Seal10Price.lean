import ProximityPrize.SubmissionLower.LinkShape92
import ProximityPrize.SubmissionLower.Seal10Subst
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.NativeAffineShave6978
import ProximityPrize.SubmissionLower.Port80_36
open Koala6971.Order2.Seal83



/-! Price both interpolation arguments with the same native graph and
one integer rounding lemma. The physical degree remains an argument. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Part38
open Research6969
/-- Keep the singular part integral and apply the floor once to the rest. -/
theorem price_floor {m b c n d A:ℕ} (pos:0 < A)
    (raw: (m:ℚ) ≤ (b:ℚ) + (c:ℚ) * MarkedAdaptive.price n d A ^ 2) :
    m ≤ b + c * (2 * n * d) ^ 2 / A ^ 2:=by
  have hd: (0:ℚ) < (A:ℚ) ^ 2:=by positivity
  unfold MarkedAdaptive.price at raw
  rw [div_pow,← mul_div_assoc] at raw
  have scaled:=mul_le_mul_of_nonneg_right raw hd.le
  rw [add_mul,div_mul_cancel₀ _ hd.ne'] at scaled
  have hn:m * A ^ 2 ≤ b * A ^ 2 + c * (2 * n * d) ^ 2:=by exact_mod_cast scaled
  have ht:m - b ≤ c * (2 * n * d) ^ 2 / A ^ 2:=by
    apply (Nat.le_div_iff_mul_le (pow_pos pos 2)).mpr
    rw [Nat.sub_mul]
    omega
  omega

end Koala6980.Part38


namespace Koala6980.Seal10
open K1 (I K p)
open K1_14 (Jet Equation atX jetAt)
open K1_14_2_2_2_1 (jetDegree seedDegree seedDegree_le)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969
open Part37 (jetAt_iff_graph_law)

/-- Round once, after removing all singular incidences. There is no
assumption on the value of a graph denominator at an incident mark. -/
theorem projected_at {d:ℕ} {u del} {M:P1.ModelAt 34203 u del} {Γ T:Finset K}
    (F:P1.FamilyAt 179506 M Γ) (sub:T ⊆ Γ)
    (physical:131071 + M.overhead.toNat ≤ d) (gap:d < 179506)
    {a s g v:ℕ} (ha:2 ≤ a) (hs:0 < s) (small: (2 * a - 1) * s < p)
    {G:Jet} (prime:Prime G) (slope:G.natDegree = 1)
    (grade:jetDegree G = a) (seed:seedDegree G ≤ s)
    (roots: ∀ γ ∈ T,jetAt G (M.label γ) (F.scalar γ) = 0)
    {H:Equation} (hn:H ≠ 0) (hd:H.natDegree ≤ g)
    (hv: ∀ i,(H.coeff i).totalDegree ≤ v)
    (onMark: ∀ γ ∈ T,
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0) :
    T.card ≤ (2 * a - 1) * ((p + 1) * s) +
      (g * s ^ 2 + 2 * v * (a - 1) * s) * (2 * 262144 * d) ^ 2 / 179506 ^ 2:=by
  obtain ⟨row,N,gp,poly,degree⟩:=HelperGraph.of_prime prime slope
  have gd:row.graphDegree = a:=degree.trans grade
  have caps: ∀ j i,((N.poly.coeff j).coeff i).totalDegree ≤ s:=by
    rw [poly]
    exact (seedDegree_le G s).mp seed
  have law: ∀ γ ∈ T,
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ))
          (Research6966.NativeGraphExceptional.den N) * atX (F.scalar γ).derivative =
        evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ))
          (Research6966.NativeGraphExceptional.rhs N):=by
    intro γ hγ
    unfold Research6966.NativeGraphExceptional.den Research6966.NativeGraphExceptional.rhs
    rw [poly]
    exact (jetAt_iff_graph_law slope _ _).mp (roots γ hγ)
  have possible:179506 ≤ Fintype.card I:=by
    rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
    decide
  have price:=NativeSurfaceCount.price_equation (d:=d) (U:=s) (V:=v) F sub hn N gp
    (by omega) hs caps hv (by rw [gd]; exact small)
    (by omega) (by omega) gap possible (gap.trans (by decide)) law onMark
  rw [gd,show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)] at price
  apply Part38.price_floor (m:=T.card) (b:= (2*a-1)*((p+1)*s))
    (c:=g * s^2 + 2 * v * (a-1) * s) (n:=262144) (d:=d) (A:=179506) (by decide)
  refine price.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right (s ^ 2) hd)
    (2 * v * (a - 1) * s))

end Koala6980.Seal10

namespace Koala6980.Part37
open K1 (I K p)
open K1_14 (Jet Equation atX jetAt)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969

/-- Price any nonzero auxiliary equation on a slope-one prime at the
middle-window physical degree. No separability of the equation is used. -/
theorem projected_card_le {u del} {M:P1.ModelAt 34203 u del} {Γ T:Finset K}
    (F:P1.FamilyAt 179506 M Γ) (sub:T ⊆ Γ) (hi:M.overhead.toNat ≤ 3062)
    {a s g v:ℕ} (ha:2 ≤ a) (hs:0 < s) (small: (2 * a - 1) * s < p)
    {G:Jet} (prime:Prime G) (slope:G.natDegree = 1)
    (grade:jetDegree G = a) (seed:seedDegree G ≤ s)
    (roots: ∀ γ ∈ T,jetAt G (M.label γ) (F.scalar γ) = 0)
    {H:Equation} (hn:H ≠ 0) (hd:H.natDegree ≤ g)
    (hv: ∀ i,(H.coeff i).totalDegree ≤ v)
    (onMark: ∀ γ ∈ T,
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0) :
    T.card ≤ (2 * a - 1) * ((p + 1) * s) +
      (g * s ^ 2 + 2 * v * (a - 1) * s) * (2 * 262144 * 134133) ^ 2 / 179506 ^ 2:=by
  exact Seal10.projected_at (d:=134133) F sub (by omega) (by decide) ha hs small
    prime slope grade seed roots hn hd hv onMark

/-- Exact middle-window fee, rounding down only the regular count. -/
def projected92 (a s:ℕ):ℕ:=
  (2 * a - 1) * ((p + 1) * s) +
    ((85 + 34 * (a - 1)) * s ^ 2 + 2 * (1117 + 34 * s) * (a - 1) * s) *
      (2 * 262144 * 134133) ^ 2 / 179506 ^ 2

def o2Price (a s:ℕ):ℕ:=
  max ((2 * a - 1) * ((p + 1) * s) +
    Part36.orderTwoCoeff (a - 1) s * (2 * 262144 * 134133) ^ 2 / 179506 ^ 2)
    (projected92 a s)

end Koala6980.Part37

namespace Koala6980.Part37
noncomputable section
open K1 (K p)
open K1_14 (Jet jetAt)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Koala6971.Order2.Seal83 (jacDet)
/-- Allocation 01, §13, nonzero-Jacobian case for any assigned subset. -/
theorem card_le_o2 {u del} {M:P1.ModelAt 34203 u del} {Γ T:Finset K}
    (F:P1.FamilyAt 179506 M Γ) (sub:T ⊆ Γ)
    (lo:2659 ≤ M.overhead.toNat) (hi:M.overhead.toNat ≤ 3062)
    {G:Jet} {a s:ℕ} (ha:2 ≤ a) (ha' :a ≤ 7) (hs:1 ≤ s) (hs' :s ≤ 55)
    (prime:Prime G) (slope:G.natDegree = 1)
    (grade:jetDegree G = a) (seed:seedDegree G ≤ s) (hJ:jacDet G ≠ 0)
    (roots: ∀ γ ∈ T,jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ o2Price a s:=by
  obtain ⟨H,hn,hd,hv,onMark⟩:=
    Koala6992.LinkShape.equation_of_family F lo hi ha slope grade.le seed hJ
  have small: (2 * a - 1) * s < p:=by
    change (2 * a - 1) * s < 2130706433
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega:2 * a - 1 ≤ 13) hs') (by decide)
  exact (projected_card_le F sub hi ha hs small prime slope grade seed roots hn hd hv
    (fun γ hγ => onMark γ (sub hγ) (roots γ hγ))).trans (le_max_right ..)


end
end Koala6980.Part37

namespace Koala6980.Join04
noncomputable section
open Polynomial Finset
open K1 (I K p)
open K1_14 (Equation Jet Shape FX L jetAt graphEval atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open K1_14_3 (SeedField Surface Parent ProjectedProduct)
open Research6966 Research6969
open Koala6978.NativeAffineShave (tightAffineFee price_floor_tight)
open scoped Polynomial Classical BigOperators Differential

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34203 u del}
  {Γ T:Finset K} {G:Jet}

section OrderTwo
open Koala6971.Order2
attribute [local instance] Research6966.GenericPhysicalCentre.physical
  Research6966.GenericPhysicalCentre.seeds

/-- The ordinary second derivative in the separation argument equals twice
the Hasse jet used by the interpolation bank. Only the rational function
field is used for cancellation. This leaves singular labels in the fibre. -/
theorem clear_jacobian (slope:G.natDegree = 1) (zero:jacDet G = 0) :
    Part36.jacNum (G.coeff 1) (-G.coeff 0) = 0:=by
  have top:G.coeff 1 ≠ 0:=by
    rw [← slope,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro e; simp [e] at slope)
  let ι:=algebraMap Equation K0
  have inj:Function.Injective ι:=IsFractionRing.injective Equation K0
  have den:ι (G.coeff 1) ≠ 0:= (map_ne_zero_iff ι inj).mpr top
  have dx (P:Equation):eqDX P = Differential.mapCoeffs P:=by
    apply Polynomial.ext
    intro i
    rw [eqDX_coeff,Differential.coeff_mapCoeffs]
  have dz (i:Fin 2) (P:Equation):eqDZ i P = Part36.seedD i P:=by
    apply Polynomial.ext
    intro k
    rw [eqDZ_coeff,Part36.seedD_coeff]
  refine Part36.jacNum_of_rational ι inj (fun i x => dZ i x)
    (fun i => (dZ i).leibniz) ?_ (V:=y1Star G) (W:=y2Star G) ?_ ?_ zero
  · intro i P
    rw [← dz]
    exact liftDerivFrac_alg (eqDZ i) P
  · rw [map_neg,mul_comm]
    exact div_mul_cancel₀ _ den
  · have eq:Part36.advance (G.coeff 1) (-G.coeff 0) 1 (-G.coeff 0) = P2 G:=by
      rw [Part36.advance_neg]
      simp only [P2,dx]
    rw [eq,y2Star_eq_div G top]
    change ι (G.coeff 1) ^ 3 * (2 * (ι (P2 G) / (2 * ι (G.coeff 1) ^ 3))) = _
    rw [← mul_assoc,mul_comm (_ ^ 3),mul_comm,div_mul_cancel₀ _ (mul_ne_zero two_ne_zero_K0 (pow_ne_zero _ den))]

theorem small_graph (F:P1.FamilyAt 179506 M Γ) (sub:T ⊆ Γ)
    (lo:2659 ≤ M.overhead.toNat) (hi:M.overhead.toNat ≤ 3062)
    {a s:ℕ} (ha:2 ≤ a) (ha' :a ≤ 7) (hs:2 ≤ s) (hs' :s ≤ 55)
    (prime:Prime G) (slope:G.natDegree = 1)
    (grade:jetDegree G = a) (seed:seedDegree G ≤ s)
    (roots: ∀ x ∈ T,jetAt G (M.label x) (F.scalar x) = 0) :
    T.card ≤ Part37.o2Price a s:=by
  by_cases zero:jacDet G = 0
  · have bound:=Part36.zero_jacobian F sub (by omega) ha ha' hs hs' prime slope
      ((jetDegree_le G a).mp grade.le) ((seedDegree_le G s).mp seed)
      (clear_jacobian slope zero) roots
    have eq: (2 * (Fintype.card I:ℚ) * 134133 / 179506) =
        MarkedAdaptive.price 262144 134133 179506:=by
      rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
      norm_num [MarkedAdaptive.price]
    rw [eq] at bound
    exact (Part38.price_floor (m:=T.card) (b:= (2*a-1)*((p+1)*s))
      (c:=Part36.orderTwoCoeff (a-1) s) (n:=262144) (d:=134133)
      (A:=179506) (by decide) bound).trans (le_max_left ..)
  · exact Part37.card_le_o2 F sub lo hi ha ha' (by omega) hs' prime slope grade seed zero roots

end OrderTwo

/-- The kernel of evaluation itself is a valid owner for the affine tariff. -/
theorem affine_graph (F:P1.FamilyAt 179506 M Γ) (sub:T ⊆ Γ)
    (hi:M.overhead.toNat ≤ 3062) {s:ℕ} (small:s < p)
    (prime:Prime G) (slope:G.natDegree = 1)
    (grade:jetDegree G = 1) (seed:seedDegree G ≤ s)
    (roots: ∀ x ∈ T,jetAt G (M.label x) (F.scalar x) = 0) :
    T.card ≤ tightAffineFee 179506 134133 s:=by
  obtain ⟨R,N,gp,eq,deg⟩:=HelperGraph.of_prime prime slope
  let ev (x:K):=eval₂RingHom (eval₂RingHom (graphEval (M.label x)) (atX (F.scalar x)))
    (atX (F.scalar x).derivative)
  let q (x:K):Surface:= ⟨RingHom.ker (ev x),RingHom.ker_isPrime _⟩
  have own:NativeAffineRows.Owned F T (T.image q) N:=by
    intro z hz
    refine ⟨q z,mem_image.mpr ⟨z,hz,rfl⟩,?_,fun _ h => h⟩
    rw [eq]
    exact roots z hz
  refine price_floor_tight F sub N gp (deg.trans grade) s ?_ small 134133 (by omega)
    (by decide) (by decide) (by decide) own
  intro j i
  rw [eq]
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  rw [← Finsupp.degree_eq_weight_one]
  exact (MvPolynomial.le_totalDegree hm).trans ((seedDegree_le G s).mp seed j i)


end
end Koala6980.Join04
