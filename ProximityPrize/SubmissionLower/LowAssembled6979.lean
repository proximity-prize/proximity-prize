import ProximityPrize.SubmissionLower.Low93Part01
import ProximityPrize.SubmissionLower.LowFactors6979
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace Koala6979.Join03
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row PoleData embed extend OrderAt InBox Shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (genToGeo orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_pos_of_mem orderAtPrimeGen_mul height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo
  exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two
  mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (Sym sym_iff PrimeCases)
open scoped BigOperators Classical
variable {w:Word} {Γ:Finset K} {s:Messages}
open MvPolynomial (pderiv)
variable {T:Finset Surface} {E:Jets}
variable {wt:Surface → ℕ}

section Splitting

open Koala6978.Jet4.AlgGeo (cycleWeight cycleLength)
open K1_13_6 (GeoJets markIdeal)

variable {P:Surface} {«Z» :Ideal GeoJets} {g q:Jets} {n:ℕ}

/-- Use the length in the native polynomial algebra for both the
filtration estimate and the local parameter calculation. -/
theorem native_multiplicity (hp:P.IsPrime)
    (hlen:Part24.lengthAt (Ideal.span {g,q}) ⟨P,hp⟩ = (n:ℕ∞)) :
    Part26.pairLength P hp g q = (n:ℕ∞) ∧ cycleWeight (Part23.pairIdeal g q) P = n:=by
  refine ⟨hlen,?_⟩
  rw [Part23.pairIdeal_eq,cycleWeight,dif_pos hp]
  change (Part24.lengthAt (Ideal.span {g,q}) ⟨P,hp⟩).toNat = n
  simp [hlen]

/-- One tangent direction handles all assigned marks. The dichotomy
separates the descent of a nonsplit prime from the proper cut used for
split removal. Neither conclusion assumes the prime is retained. -/
theorem split_or_descend (hP: (Ideal.span {g,q}).IsMinimalPrime P)
    (hrel:IsRelPrime g q) (hs:pderiv 3 g ∉ P)
    (hlen:Part24.lengthAt (Ideal.span {g,q}) ⟨P,hP.isPrime⟩ = (n:ℕ∞))
    (hn:n ≤ 386 * 32160)
    (smooth:letI:P.IsPrime:=hP.isPrime; Algebra.FormallySmooth GenericField
      (IsLocalRing.ResidueField (Localization.AtPrime P)))
    (hz: «Z».IsPrime) (hover: «Z».comap Part25.base = P)
    (hm: ∀ a ∈ Γ,Part25.Assigned P (extend (s a)))
    (hfac: ∀ a ∈ Γ,∃ d:IsDomain (Part26.MarkChart g (extend (s a))),
      letI:=d
      UniqueFactorizationMonoid (Part26.MarkChart g (extend (s a)))) :
    P.map Part25.base = «Z» ∨ ∃ t,Part25.AssignedCut P g q n Γ s t:=by
  letI:P.IsPrime:=hP.isPrime
  have hg:g ∈ P:=hP.le (Ideal.subset_span (by simp))
  have hq:q ∈ P:=hP.le (Ideal.subset_span (by simp))
  have proper (d:Jets) (hd:d ∉ P) (hdv:g ∣ d*q):False:=
    hd (P.mem_of_dvd (hrel.dvd_of_dvd_mul_right hdv) hg)
  obtain ⟨i,x,hx,hdx⟩:=Part25.exists_direction hg hq hs proper smooth
  have hdir: ∃ y ∈ P,Part26.tangent g i y ∉ P:=by
    refine ⟨x,hx,?_⟩
    rw [Part26.tangent_apply]
    rwa [Part25.implicit_apply] at hdx
  rcases Part26.assigned_dichotomy hP hrel hs (native_multiplicity hP.isPrime hlen).1
      (Part26.length_guard hn) i hdir hz hover with he | hcut
  · exact Or.inl he
  let t:Jets:= (Part26.tangent g i)^[n] q
  have native (a:K) (ha:a ∈ Γ) :
      t ∈ Part25.contact (mark s a) g n:=by
    obtain ⟨d,hf⟩:=hfac a ha
    letI:IsDomain (Part26.MarkChart g (extend (s a))):=d
    letI:UniqueFactorizationMonoid (Part26.MarkChart g (extend (s a))):=hf
    have h:=hcut.assigned (extend (s a)) (Part25.branch_le_mark hover (hm a ha).native)
    rw [← Part26.mark_comap] at h
    exact h
  refine Or.inr ⟨t,hcut.proper,?_,hcut.weight,native,?_⟩
  · intro B hB ht
    exact hcut.proper (hB.le (show t ∈ B.comap Part25.base from ht))
  · intro a ha
    have h:=Ideal.mem_map_of_mem Part25.base (native a ha)
    unfold Part25.contact mark at h
    rw [Ideal.map_sup,Ideal.map_pow,Part25.map_nativeMark,Ideal.map_span,
      Set.image_singleton] at h
    exact h

/-- Mass at the actual slope (b,j+1), measured by Part23 on native
primes. The direction includes the positive last slack of the graph. -/
def direction (b j:ℕ):Part23.Caps 2:= ![b,j+1]

theorem direction_pos {b:ℕ} (hb:0 < b) (j:ℕ): ∀ i,0 < direction b j i:=by
  intro i
  fin_cases i
  · exact hb
  · exact Nat.succ_pos _

def surfaceMass {b:ℕ} (hb:0 < b) (j:ℕ) (P:Surface):ℝ:=
  Part23.delta (Part23.four.along GenericField (direction b j) (direction_pos hb j)) P 2

/-- Aggregate the split payments or any smaller component charges at
this slope. The finite difference is valid at every positive scale. -/
theorem regular_pair_budget {b j:ℕ} (hb:0 < b) (hg:Irreducible g)
    (hrel:IsRelPrime g q) (hdeg: (shape4 g).b = b) (hidx: (shape4 g).j = j)
    (hbox:InBox (shape4 q) Part41.bank)
    (S:Finset Surface) (hmin: ∀ P ∈ S,(Ideal.span {g,q}).IsMinimalPrime P)
    (n:Surface → ℕ)
    (hlen: ∀ P (h:P ∈ S),
      Part24.lengthAt (Ideal.span {g,q}) ⟨P,(hmin P h).isPrime⟩ = (n P:ℕ∞))
    (labels:Surface → Finset K) {rate:ℝ} (hr:0 ≤ rate)
    (hper: ∀ P ∈ S,((labels P).card:ℝ) ≤ rate * ((n P:ℝ) * surfaceMass hb j P))
    {l:ℕ} (hl:0 < l) :
    ((S.biUnion labels).card:ℝ) ≤ rate *
      ((Nat.factorial 2:ℝ) * Part23.Weights.vol₂ Part23.four.vol
        (l • direction b j) ![b,j] ![32160,13920] / (l:ℝ)^2):=by
  have hq:q ∉ Ideal.span {g}:=fun h =>
    hg.not_isUnit (hrel (dvd_refl _) (Ideal.mem_span_singleton.mp h))
  have hdeg' :Part23.four.degrees g = ![b,j]:=by
    funext i
    fin_cases i
    · exact (shape4_b_eq g).symm.trans hdeg
    · exact hidx
  have hbox' :q ∈ Part23.four.box GenericField ![32160,13920]:=by
    apply Part23.four.mem_box.mpr
    intro i
    fin_cases i
    · exact (shape4_b_eq q).symm.le.trans hbox.1
    · exact hbox.2.1
  have h:=Part23.low_four_pair (UniqueFactorizationMonoid.irreducible_iff_prime.mp hg)
    hq hdeg' hbox' (direction_pos hb j) S (by rw [Part23.pairIdeal_eq]; exact hmin) hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hr)
  have hc: (S.biUnion labels).card ≤ ∑ P ∈ S,(labels P).card:=card_biUnion_le
  have hc' : ((S.biUnion labels).card:ℝ) ≤ ((∑ P ∈ S,(labels P).card:ℕ):ℝ):=
    Nat.cast_le.mpr hc
  rw [Nat.cast_sum] at hc'
  refine hc'.trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun P hP => ?_
  rw [(native_multiplicity (hmin P hP).isPrime (hlen P hP)).2]
  exact hper P hP

end Splitting


/-- Unconditional low-family output before geometric payments. The
physical rows, generic factors and mark ideals all use F.scalar. -/
theorem low_data {u:P1.Words} {del:Finset I} (M:P1.ModelAt 34203 u del)
    (F:P1.FamilyAt 179506 M Γ) (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2411) :
    Part19.Messages6979 M.word Γ F.scalar ∧ Occupancy M.word Γ F.scalar ∧
    ∃ P:PoleData Γ F.scalar,Part20.Aligned M P ∧ Restored M.word P ∧
    ∃ R:Row 4,Point Γ F.scalar R ∧
    ∃ H:Head M.word,H.Full ∧ ν H.product ≤ 80 ∧
    (∀ U ⊆ H.factors,Feasible (∑ f ∈ U,(shape4 f).b) (∑ f ∈ U,(shape4 f).j)) ∧
    ∃ S,RadicalFactors (Part21.generic R) S ∧
      ∀ a ∈ Γ,∃ f ∈ S,f ∈ mark F.scalar a:=by
  obtain ⟨m,P,al⟩:=Part20.of_family M F lo hi
  have hm:=Part19.messages_of_family M F hi
  obtain ⟨R,hp⟩:=point_of_good (Part21.good_of_family F hi)
  obtain ⟨H,hH⟩:=full_head M.word
  refine ⟨hm,occupancy hm,P,al,restored m P,R,hp,H,hH,?_,H.feasible,point_factors hp⟩
  have h:=H.weight_le
  unfold ν at h ⊢
  rw [H.shape.1,H.shape.2.1,mul_sum]
  rwa [sum_add_distrib] at h

/-- Remaining input to the low window. The point equation, complete early
product, radical factor cover, restored hits, and the occupancy test are
available before constructing the local deletion sets and prices. -/
def GeometricInput:Prop:=
  ∀ (u:P1.Words) (del:Finset I) (M:P1.ModelAt 34203 u del) (Γ:Finset K)
    (F:P1.FamilyAt 179506 M Γ),1 ≤ M.overhead → M.overhead ≤ 2411 →
    Part19.Messages6979 M.word Γ F.scalar → Occupancy M.word Γ F.scalar →
    ∀ P:PoleData Γ F.scalar,Part20.Aligned M P → Restored M.word P →
    ∀ R:Row 4,Point Γ F.scalar R →
    ∀ H:Head M.word,H.Full →
    ∀ S,RadicalFactors (Part21.generic R) S →
    (∀ a ∈ Γ,∃ f ∈ S,f ∈ mark F.scalar a) →
    ∃ D:Removal M.word Γ F.scalar R,D.Payable

/-- A payable removal already covers the seed and the entire head fee
within the original budget. This bound is conditional on that payment. -/
theorem low_paper (h:GeometricInput) :
    Koala6993.LowPart01.WindowBound 1 2411 274662973133441317:=by
  intro u del M Γ F lo hi
  obtain ⟨hm,occ,P,al,res,R,hp,H,hH,_,_,S,hS,hcov⟩:=low_data M F lo hi
  obtain ⟨D,pay⟩:=h u del M Γ F lo hi hm occ P al res R hp H hH S hS hcov
  exact (D.settle hp pay).1

/-- Express the conditional bound at the ceiling for the 179516 low window. -/
theorem low (h:GeometricInput) :
    Koala6993.LowPart01.WindowBound 1 2411 274662973133441317:=by
  intro u del M Γ F lo hi
  exact (low_paper h u del M Γ F lo hi).trans (by decide)

end
end Koala6979.Join03
