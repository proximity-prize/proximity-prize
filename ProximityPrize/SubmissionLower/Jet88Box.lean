import ProximityPrize.SubmissionLower.Z6969Pack0534

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

abbrev Base := Option (Fin 2)
abbrev Coord := Option Base
abbrev Word (F : Type*) [CommSemiring F] := MvPolynomial Coord F
def wz (x : Coord) := x.elim 1 (fun _ => 0)
def wy (x : Coord) := x.elim 0 (fun y => y.elim 1 (fun _ => 0))
def wu (x : Coord) := x.elim 0 (fun y => y.elim 0 (fun _ => 1))

theorem ewz (m : Coord →₀ ℕ) : m.weight wz = m none :=
  Finsupp.weight_elim_one_zero m
theorem ewy (m : Coord →₀ ℕ) : m.weight wy = m.some none := by
  have v := Finsupp.weight_optionElim 0 (fun y : Base => y.elim 1 (fun _ => 0)) m.some (m none)
  rw [Finsupp.optionElim_some, Finsupp.weight_elim_one_zero] at v
  unfold wy
  simpa using v
theorem ewu (m : Coord →₀ ℕ) : m.weight wu = m.some.some.degree := by
  have v := Finsupp.weight_optionElim 0 (fun y : Base => y.elim 0 (fun _ => 1)) m.some (m none)
  rw [Finsupp.optionElim_some, Finsupp.weight_elim_zero_one] at v
  unfold wu
  simpa using v

def joint (x : Coord) := wz x + wy x
theorem ejoin (m : Coord →₀ ℕ) : m.weight joint = m none + m.some none := by
  rw [← ewz,←ewy, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.weight_apply]
  simp only [joint,Finsupp.sum,nsmul_eq_mul,Nat.mul_add,Finset.sum_add_distrib]


def pts (z y u : ℕ) : Set (Coord →₀ ℕ) :=
  {m | m none ≤ z ∧ m none + m.some none ≤ y ∧ m.some.some.degree ≤ u}

def split (z y u : ℕ) :
    pts z y u ≃ Σ i : Fin (min z y + 1), ↥(bidegreeExponents (Fin 2) (y-i.val) u) where
  toFun m := ⟨⟨m.1 none, by have := m.2.1; have := m.2.2.1; omega⟩,
    ⟨m.1.some, mem_bidegreeExponents.mpr ⟨by change m.1.some none ≤ y - m.1 none; have h := m.2.2.1; omega,m.2.2.2⟩⟩⟩
  invFun p := ⟨p.2.1.optionElim p.1.1, by
    change _ ≤ z ∧ _ + _ ≤ y ∧ _ ≤ u
    rw [Finsupp.optionElim_apply_none, Finsupp.some_optionElim]
    have h := p.1.2
    obtain ⟨a,b⟩ := mem_bidegreeExponents.mp p.2.2
    exact ⟨by omega,by omega,b⟩⟩
  left_inv m := Subtype.ext (Finsupp.optionElim_some m.1)
  right_inv p := by
    rcases p with ⟨⟨i,hi⟩,⟨q,hq⟩⟩
    simp [Finsupp.some_optionElim]
    refine (Subtype.heq_iff_coe_eq ?_).2 rfl
    intro x; simp [Finsupp.optionElim_apply_none]

instance pts_finite (z y u : ℕ) : Finite (pts z y u) :=
  Finite.of_equiv _ (split z y u).symm

variable {F : Type*} [Field F]
def box (F : Type*) [Field F] (z y u : ℕ) : Submodule F (Word F) :=
  restrictSupport F (pts z y u)
instance box_finite (z y u : ℕ) : Module.Finite F (box F z y u) :=
  restrictSupport_finite (Set.toFinite _)
def size (z y u : ℕ) :=
  ∑ i ∈ Finset.range (min z y + 1), ((y-i+1) * (u+2).choose 2)
theorem rk (z y u : ℕ) : Module.finrank F (box F z y u) = size z y u := by
  rw [box, Module.finrank_eq_nat_card_basis (basisRestrictSupport F _),
    Nat.card_congr (split z y u), Nat.card_sigma]
  simp only [Nat.card_coe_set_eq, ncard_bidegreeExponents, Nat.card_fin, size]
  exact Fin.sum_univ_eq_sum_range (fun i => (y-i+1) * (u+2).choose 2) _
theorem mem_box {z y u : ℕ} {P : Word F} :
    P ∈ box F z y u ↔ P.weightedTotalDegree wz ≤ z ∧
        P.weightedTotalDegree joint ≤ y ∧ P.weightedTotalDegree wu ≤ u := by
  change (∀ m ∈ P.support, m none ≤ z ∧ m none + m.some none ≤ y ∧ m.some.some.degree ≤ u) ↔ _
  simp only [weightedTotalDegree, Finset.sup_le_iff, ewz, ejoin, ewu]
  grind

theorem box_mul {c a b z y u : ℕ} {P Q : Word F}
    (p : P ∈ box F c a b) (q : Q ∈ box F z y u) :
    P*Q ∈ box F (c+z) (a+y) (b+u) := by
  rw [mem_box] at p q ⊢
  exact ⟨(weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add p.1 q.1),
    (weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add p.2.1 q.2.1),
    (weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add p.2.2 q.2.2)⟩

def pack (F : Type*) [Field F] (r s : ℕ) :
    MvPolynomial (pts 1 r s) F →ₐ[F] Word F :=
  aeval fun m => monomial m.1 1
theorem pack_surj {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    Function.Surjective (pack F r s) := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, by simp [pack]⟩
  | add P Q hp hq =>
    obtain ⟨P', rfl⟩ := hp
    obtain ⟨Q', rfl⟩ := hq
    exact ⟨P' + Q', map_add _ _ _⟩
  | mul_X P i hp =>
    obtain ⟨P', rfl⟩ := hp
    have hi : Finsupp.single i 1 ∈ pts 1 r s := by
      rcases i with _|(_|i) <;>
        simp [pts, Finsupp.some_single_none, Finsupp.some_single_some] <;> omega
    exact ⟨P' * MvPolynomial.X ⟨_, hi⟩, by rw [map_mul, pack, aeval_X, MvPolynomial.X]⟩
theorem pack_mem {r s N : ℕ} {P : MvPolynomial (pts 1 r s) F} (hP : P.totalDegree ≤ N) :
    pack F r s P ∈ box F N (r*N) (s*N) := by
  have key (w : Coord → ℕ) (c : ℕ) (hw : ∀ m : pts 1 r s, m.1.weight w ≤ c) :
      (pack F r s P).weightedTotalDegree w ≤ c * N := by
    refine (weightedTotalDegree_aeval_le_of_le (fun _ ↦ c) w _ P fun m ↦ ?_).trans ?_
    · exact (Finset.sup_le fun d hd ↦ by
        rw [Finset.mem_singleton.mp (support_monomial_subset hd)]; exact hw m)
    · refine Finset.sup_le fun d hd ↦ ?_
      have hd' : d.weight (fun _ ↦ c) = c * d.degree := by
        rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Finset.mul_sum]
        simp [mul_comm]
      rw [hd']
      exact Nat.mul_le_mul_left c ((le_totalDegree hd).trans hP)
  rw [mem_box]
  exact ⟨by simpa only [one_mul] using key wz 1 (fun m => by rw [ewz]; exact m.2.1),
    key joint r (fun m => by rw [ejoin]; exact m.2.2.1),
    key wu s (fun m => by rw [ewu]; exact m.2.2.2)⟩

end Research6969.Jet88


