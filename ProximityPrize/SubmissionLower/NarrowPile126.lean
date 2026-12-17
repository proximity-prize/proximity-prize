import ProximityPrize.SubmissionLower.Layer89Ledger

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
noncomputable section
namespace Layer89.Ax.Narrow126

open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (orderOn)
open scoped Classical
variable {P f G H : Jet} {S : Finset (Ideal Ambient)} {t T : Shape} {k : Fin 2} {q r:ℕ}

/-- A distinct prime may enter the product only if this threshold
really fails on one of the retained components. -/
def Miss (S : Finset (Ideal Ambient)) (P : Jet) (t : Shape) (k : Fin 2) (q : ℕ) (f : Jet) : Prop :=
  Irreducible f ∧ f ∣ P ∧ (∃ I∈S,toJet f ∈ I) ∧ ¬ Paid S t k q f

inductive Pile (S : Finset (Ideal Ambient)) (P : Jet) (t : Shape) (k : Fin 2) (q : ℕ) :
    Jet → Prop where
  | one : Pile S P t k q 1
  | add {G f : Jet} : Pile S P t k q G → Miss S P t k q f → ¬ f ∣ G → Pile S P t k q (G*f)

theorem Pile.mono (h : Pile S P t k r G) (hr : r ≤ q) : Pile S P t k q G := by
  induction h with
  | one => exact .one
  | add _ y z ih =>
    refine .add ih ⟨y.1,y.2.1,y.2.2.1,?_⟩ z
    intro pay
    apply y.2.2.2
    intro a ha
    refine le_trans (sum_le_sum fun I _ => ?_) (pay a ha)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)

theorem Miss.slope (h : Miss S P t k q f) (s : Stage S P t) (nz : P ≠ 0)
    (pq : 0 < q) (sq : q ≤ t.J) : 0 < f.natDegree := by
  have vac : Pass S t k q (fun _ => False) := by rintro Q ⟨⟩
  exact (stage_test_paid s nz pq sq vac h.1 h.2.1 h.2.2.1 h.2.2.2).2.1

theorem grow (s : Stage S P t) (nz : P ≠ 0) (pq : 0 < q) (sq : q ≤ t.J)
    (dv : G∣P) (y : Pile S P t k q G) :
    ∃ H : Jet, H ∣ P ∧ Pile S P t k q H ∧ (H = G ∨ G.natDegree < H.natDegree) ∧
      ∀ I∈S, ¬ AllPaid S t k P I q → toJet H ∈ I := by
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  let c (n:ℕ) : Prop := ∃ H : Jet, H ∣ P ∧ Pile S P t k q H ∧
    (H = G ∨ G.natDegree < H.natDegree) ∧ H.natDegree = n
  let U := (range (P.natDegree + 1)).filter c
  have mem {H : Jet} (hp : H ∣ P) (pp : Pile S P t k q H)
      (b : H = G ∨ G.natDegree < H.natDegree) : H.natDegree ∈ U :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (natDegree_le_of_dvd hp nz)), ⟨H,hp,pp,b,rfl⟩⟩
  have ne : U.Nonempty := ⟨_,mem dv y (.inl rfl)⟩
  obtain ⟨H,hp,pp,b,e⟩ := (mem_filter.mp (max'_mem U ne)).2
  refine ⟨H,hp,pp,b,?_⟩
  intro I hi no
  unfold AllPaid at no
  push Not at no
  obtain ⟨f,ir,d,on,neg⟩ := no
  have ms : Miss S P t k q f := ⟨ir,d,⟨I,hi,on⟩,neg⟩
  have div : f ∣ H := by
    by_contra nf
    have d1 : H*f ∣ P := by
      obtain ⟨a,ea⟩:=hp
      rw [ea] at d ⊢
      exact mul_dvd_mul_left H ((ir.prime.dvd_or_dvd d).resolve_left nf)
    have inc : H.natDegree < (H*f).natDegree := by
      rw [natDegree_mul (ne_zero_of_dvd_ne_zero nz hp) ir.ne_zero]
      exact Nat.lt_add_of_pos_right (ms.slope s nz pq sq)
    have gt : G.natDegree < (H*f).natDegree := by rcases b with rfl|b <;> omega
    have top := le_max' _ _ (mem d1 (.add pp ms nf) (.inr gt))
    omega
  exact I.mem_of_dvd (map_dvd toJet div) on

theorem Pile.force (y : Pile S P t k q G) (s : Stage S P t) (nz : P ≠ 0)
    (pq : 0 < q) (sq : q ≤ t.J) {V : Jet → Prop} (test : Pass S t k q V)
    {bag : Stock P} (src : Stage.Test P bag V) (dv : G ∣ P) : bag.forced G := by
  induction y with
  | one => exact bag.unit
  | @add G f _ x no ih =>
    have dg : G ∣ P := (dvd_mul_right G f).trans dv
    obtain ⟨u,j,b⟩:=stage_test_paid s nz pq sq test x.1 x.2.1 x.2.2.1 x.2.2.2
    exact bag.join dg x.2.1 x.1 no (ih dg) (src f x.1 x.2.1 u j b)

theorem pay_scale (old : Paid S T k r f) (pos : 0 < r)
    (ok : q * fee T k f ≤ r * fee t k f) : Paid S t k q f := by
  intro a ha
  apply le_of_mul_le_mul_left _ pos
  refine le_trans (le_of_eq ?_) ((Nat.mul_le_mul_left q (old a ha)).trans ok)
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun I _ => by ring

theorem Pile.press (y : Pile S P t k q G) (pos : 0 < r)
    (first : ∀ I∈S, AllPaid S T k P I r) :
    r * fee t k G ≤ q * fee T k G := by
  induction y with
  | one => simp [fee,wid]
  | @add G f g h nd ih =>
    obtain ⟨I,hi,on⟩ := h.2.2.1
    have gn : G ≠ 0 := fun h0 => nd (h0 ▸ dvd_zero _)
    have z := le_of_not_ge (fun e => h.2.2.2 (pay_scale (first I hi f h.1 h.2.1 on) pos e))
    rw [fee_add gn h.1.ne_zero, fee_add gn h.1.ne_zero, mul_add, mul_add]
    exact Nat.add_le_add ih z

end Layer89.Ax.Narrow126
end
