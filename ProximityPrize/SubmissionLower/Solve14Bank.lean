import ProximityPrize.SubmissionLower.Link09Pole
import ProximityPrize.SubmissionLower.Proof04
import ProximityPrize.SubmissionLower.Port79_19
/-!
# Lower equation in the native five-variable chart

All labels use a single seed exception and a single lower product.
The degree, index, separant, and open graph refer to the original row.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Solve14
noncomputable section
open P1 (K I)
open K1_13 (Geom extend PoleData Row atJet)
open K1_13_4 (trajectory)
open K1_13_6 (GenericField)
open Koala6978.Jet4 (jetPoint5 evalGeneric5 polyToGeneric_injective)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv atJet_liftRow cycleWeight)
open Proof04 (rowMap up mark3 mark5 slope deg idx chartSlices graphEq graphSection
  graphPrime sectionIdeal locus tri)
open Part23 (five four graphDirection pairIdeal Upper delta)
open Finset

abbrev Three:=Part23.Jets GenericField 3
abbrev Four:=Part23.Jets GenericField 4
abbrev Five:=Part23.Jets GenericField 5
abbrev Labels:=Finset K
abbrev Scalar:=K → Polynomial K
variable {Γ Δ E:Labels} {s:Scalar} {w:I → K}

theorem mark3_eq (S:Polynomial Geom) :
    mark3 S = RingHom.ker (MvPolynomial.eval (trajectory S)):=by
  have h: ((evalGeneric5 S).comp up).comp up = MvPolynomial.eval (trajectory S):=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [up,evalGeneric5]
    · intro i
      simp [up,evalGeneric5,jetPoint5,trajectory,K1_13.jet]
  unfold mark3 mark5
  rw [RingHom.comap_ker,RingHom.comap_ker,h]

theorem jets_inj (hm:Part19.Messages6979 w Γ s) :
    Set.InjOn (fun a => jetPoint5 (extend (s a))) (Γ:Set K):=by
  intro a ha b hb h
  have h₀:=congrFun h (0:Fin 5)
  apply hm.extend_injective ha hb
  apply polyToGeneric_injective
  simpa only [jetPoint5,K1_13.jet,Fin.val_zero,Polynomial.hasseDeriv_zero'] using h₀

/-- The split into the exceptional factor and the padded resultant
is retained for consumers that use the two degree estimates separately. -/
structure Pair (Γ E:Labels) (s:Scalar) where
  r:Three
  h:Three
  nr:r ≠ 0
  nh:h ≠ 0
  rb:r.totalDegree ≤ 168211177
  rj:idx r ≤ 56879000
  hb:h.totalDegree ≤ 452
  hj:idx h ≤ 160
  contact: ∀ a ∈ Γ \ E,h ∉ mark3 (extend (s a)) → r ∈ mark3 (extend (s a)) ^ contactOrder87

def Pair.u (A:Pair Γ E s):=Proof04.lowerProduct A.r A.h

theorem Pair.sharp_index (A:Pair Γ E s):idx A.u ≤ 141162598:=by
  unfold Pair.u Proof04.lowerProduct idx
  exact (MvPolynomial.weightedTotalDegree_mul_le Fin.val _ _).trans
    ((Nat.add_le_add A.rj
      ((MvPolynomial.weightedTotalDegree_pow_le Fin.val A.h contactOrder87).trans
        (Nat.mul_le_mul_left contactOrder87 A.hj))).trans (by rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 <;> rw [h87] <;> decide))

theorem Pair.sizes (A:Pair Γ E s) :
    A.u ≠ 0 ∧ A.u.totalDegree ≤ 173906377 ∧ idx A.u ≤ 58895002:=
  Proof04.lower_product_bounds A.nr A.nh A.rb A.rj A.hb A.hj

theorem Pair.order (A:Pair Γ E s) {a:K} (ha:a ∈ Γ \ E) :
    A.u ∈ mark3 (extend (s a)) ^ contactOrder87:=by
  unfold Pair.u Proof04.lowerProduct
  have hc:=A.contact a ha
  generalize (contactOrder87:ℕ) = n at hc ⊢
  exact Proof04.lower_product_order hc

def lifted (F:Row 4):=rowMap (liftRow F)
def derived (F:Row 4):=rowMap (totalDeriv F)
def openCoord (F:Row 4):=lifted (slope F)
def graph (F:Row 4):=locus (lifted F) (derived F) (openCoord F)
/-- Both forms use the same graph and the same open set. The cost is
    certified by the degree bounds in the geometry argument. -/
structure SectionData where
  eqn : Five
  cost : ℕ → ℕ → ℝ

def original (u : Three) : SectionData := ⟨up (up u), Proof04.R₀⟩

def sectionOf (F:Row 4) (u:Solve14.SectionData):=
  sectionIdeal (lifted F) (derived F) (openCoord F) (u.eqn)
def point (s:Scalar) (a:K):=mark5 (extend (s a))

theorem lifted_mem (F:Row 4) (s:Scalar) (a:K) :
    lifted F ∈ point s a ↔ atJet F (extend (s a)) = 0:=by
  unfold lifted point
  exact (Koala6978.Jet4.atJet_eq_zero_iff_evalGeneric5 (liftRow F) _).symm.trans
    (by rw [atJet_liftRow])

/-- Both the mark and the chosen prime lie on the separant open.
The mark order concerns the lower product and remains separate from
the cycle weight of the displayed minimal prime. -/
def Through (s:Scalar) (F:Row 4) (u:Solve14.SectionData) (a:K):Prop:=
  graph F ≤ point s a ∧ openCoord F ∉ point s a ∧
    u.eqn ∈ point s a ^ contactOrder87 ∧
    ∃ P ∈ (sectionOf F u).minimalPrimesFinset,P ≤ point s a

theorem Pair.through_iff (A:Pair Γ E s) {F:Row 4} {a:K} (ha:a ∈ Γ \ E) :
    Through s F (Solve14.original A.u) a ↔
      atJet F (extend (s a)) = 0 ∧ atJet (slope F) (extend (s a)) ≠ 0:=by
  constructor
  · rintro ⟨hg,hd,_⟩
    refine ⟨(lifted_mem _ _ _).mp (hg ?_),mt (lifted_mem _ _ _).mpr hd⟩
    exact Proof04.le_sat _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  rintro ⟨hf,hs⟩
  have hd:openCoord F ∉ point s a:=mt (lifted_mem _ _ _).mp hs
  have hp: (point s a).IsPrime:=RingHom.ker_isPrime _
  refine ⟨Proof04.sat_le hp hd ?_,hd,?_⟩
  swap
  ·
    unfold point sectionOf openCoord lifted derived
    have ho:=A.order ha
    have hn:1 ≤ (contactOrder87:ℕ):=by rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 <;> omega
    generalize (contactOrder87:ℕ) = n at ho hn ⊢
    exact Proof04.marked_section hn hf hs ho
  rw [pairIdeal,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
  refine ⟨(lifted_mem _ _ _).mpr hf,?_⟩
  exact (Koala6978.Jet4.atJet_eq_zero_iff_evalGeneric5 (totalDeriv F) _).mp
    (Koala6978.Jet4.AlgGeo.totalDeriv_atJet_eq_zero hf)

/-- The filtration bounds include the full graph and lower divisor
before passing to the sums of local lengths. -/
structure SectionFacts (F : Row 4) (u : SectionData) : Prop where
  prime : (graph F).IsPrime
  graphHeight : (graph F).height = 2
  sectionPrimes : ∀ P ∈ (sectionOf F u).minimalPrimesFinset, P.height = 3

structure Geometry (F:Row 4) (u:Solve14.SectionData) {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j):Prop where
  sizes:SectionFacts F u
  graphUpper:Upper (chartSlices GenericField hb hj) (graph F) 3 (Proof04.Z b j)
  lowerUpper:Upper (chartSlices GenericField hb hj) (sectionOf F u) 2 (contactOrder87 * u.cost b j)

theorem Pair.geometry (A:Pair Γ E s) {F:Row 4} {q:Four}
    (hf:Irreducible F) (ht:0 < F.degreeOf 3)
    (hq:q ≠ 0) (hdvd:rowMap F ∣ q) (hbox:Part27.Fits 32160 13920 4320 q)
    (hb:2 ≤ deg (rowMap F)) (hj:3 ≤ idx (rowMap F)) :
    Geometry F (Solve14.original A.u) hb hj:=by
  have ht' :0 < (rowMap F).degreeOf 3:=by rw [Proof04.rowMap_deg]; exact ht
  obtain ⟨_,hj',hcap,_,hp⟩:=Proof04.factor_range ht' hq hdvd hbox
  rw [Proof04.rowMap_deg] at hp
  have prime:=Proof04.rowMap_prime hf ht
  have slope' :=Proof04.slope_proper (n:=3) hf ht hp (by decide)
  have flow:=Proof04.flow_five (f:=F) (by omega) hj
  obtain ⟨hn,hb',hi⟩:=A.sizes
  have proper:up A.u ∉ Ideal.span {rowMap F}:=by
    intro hx
    have h:=MvPolynomial.weightedTotalDegree_le_of_dvd
      (Pi.single (Fin.last 3) 1:Fin 4 → ℕ)
      (Ideal.mem_span_singleton.mp hx) (Proof04.up_ne hn)
    rw [MvPolynomial.weightedTotalDegree_piSingle,MvPolynomial.weightedTotalDegree_piSingle,
      Proof04.deg_up] at h
    exact ht'.not_ge h
  have h:=Proof04.graph_triple_upper hb hj hj' (by omega) prime slope' proper
    (five.mem_box.mpr (Proof04.deg_five _).le) flow (Proof04.lower_box hb' hi)
  have old := Proof04.physical_sizes hf ht hb hq hdvd hbox hn hb' hi
  refine ⟨⟨old.prime,old.graphHeight,fun P hP => (old.sectionPrimes P hP).1⟩,?_,?_⟩
  · unfold graph openCoord lifted derived
    rw [Proof04.rowMap_lift,Proof04.rowMap_lift,Proof04.flow_eq]
    exact (Proof04.graph_pair prime slope' hb hj flow).2
  · unfold sectionOf openCoord lifted derived
    rw [Proof04.rowMap_lift,Proof04.rowMap_lift,Proof04.flow_eq]
    intro a ha
    exact (h a ha).trans_eq (by simp only [original,Proof04.R₀]; rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 <;> rw [h87] <;> norm_num <;> ring)

end
end Koala6979.Solve14
