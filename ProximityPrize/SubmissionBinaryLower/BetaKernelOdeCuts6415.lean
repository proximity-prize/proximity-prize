import ProximityPrize.SubmissionBinaryLower.BetaKernelTableB
import ProximityPrize.SubmissionBinaryLower.BetaKernelSparseCore6410

namespace ProximityPrize.SubmissionBinaryLower.B6415Ode
open Polynomial B6407IntFarkas B6407Table4Common B6407T4Rows B6407Table4K
open B6401Params B6407Table4NonK B6407UniformExclusion BetaKernel.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
def odeRow0 : SparseRow := mkStat [(1, cI 1), (32, cI (-1)), (2, cI 2), (19, cI (-1)), (3, cI 4), (20, cI (-1)), (4, cI 2), (16, cI (-1)), (13, cI (-1))] 0
def odeRow1 : SparseRow := mkStat [(1, cI 1), (27, cI 1), (32, cI (-1)), (16, cI (-1)), (29, cI (-1))] 0
def odeRow2 : SparseRow := mkR15 row0A_2 0
def odeRow3 : SparseRow := mkR15 row0C0_2 0
def odeRow4 : SparseRow := mkR15 row0C1_2 0
def odeRow5 : SparseRow := mkEq [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))]
def odeRow6 : SparseRow := mkStat [(37, cI (-2)), (16, cI (-2)), (9, cI (-5)), (17, cI 4)] (-4)
def odeRow7 : SparseRow := mkStat [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))] 4
def odeRow8 : SparseRow := mkR15 rowC04_2 1
def odeRow9 : SparseRow := mkR15 rowC04_2 2
def odeRow10 : SparseRow := mkStat [(37, cI (-1)), (11, cI (-1)), (30, cI (-1))] (-4)
def odeRow11 : SparseRow := mkStat [(9, cI 2), (17, cI (-4)), (44, cI 4), (32, cI 4), (34, cI 4), (33, cI 5),
                (0, cI (-2)), (1, cI (-2)), (18, cI 2), (3, cI 2), (4, cI 6),
                (36, cI (-1)), (35, cI (-2)), (11, cI (-2))] 0

def leRows : Fin 7 → List SparseRow := ![
  [odeRow0, odeRow1, odeRow2, odeRow3, odeRow4],
  [odeRow0, odeRow1, odeRow2, odeRow6, odeRow7, odeRow8],
  [odeRow0, odeRow1, odeRow2, odeRow6, odeRow7, odeRow9],
  [odeRow0, odeRow1, odeRow2, odeRow10, odeRow7],
  [odeRow11, odeRow3, odeRow4],
  [odeRow11, odeRow6, odeRow7],
  [odeRow11, odeRow10, odeRow7]]

def eqRows : Fin 7 → List SparseRow := ![
  [odeRow5],
  [],
  [],
  [],
  [odeRow5],
  [],
  []]

private def rowEq (r u : SparseRow) : Bool :=
  decide (r.entries = u.entries ∧ r.rhsNum = u.rhsNum ∧ r.rhsDen = u.rhsDen)

private theorem eq_of_rowEq {r u : SparseRow} (h : rowEq r u = true) : r = u := by
  cases r
  cases u
  simp_all [rowEq]

private def contained (rr ss : List SparseRow) : Bool :=
  rr.all fun r => ss.any fun u => rowEq r u

private theorem mem_of_contained {rr ss : List SparseRow} (h : contained rr ss = true)
    {r : SparseRow} (hr : r ∈ rr) : r ∈ ss := by
  have ex := List.all_eq_true.mp h r hr
  obtain ⟨u, hu, hru⟩ := List.any_eq_true.mp ex
  exact eq_of_rowEq hru ▸ hu

private theorem containment (r v : Bool) (q : Fin 3) (j : Fin 7) :
    let rows := nativeRows (.inr ⟨r,v,q.val,j.val⟩)
    contained (leRows j) rows.1.toList = true ∧ contained (eqRows j) rows.2.toList = true := by
  revert r v q j
  decide +kernel

theorem native {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) (window : Window D) :
    ∃ j : Fin 7, (∀ r ∈ leRows j, RowSatLe (pointB S K) r) ∧
      (∀ r ∈ eqRows j, RowSatEq (pointB S K) r) := by
  classical
  obtain ⟨c0,c1,L,hc0,hN,hd,hL,_,h1,h2,_,_⟩ := Ndom_decomp
  obtain ⟨br,hq,ho,x,hx,_,_,_,_,_,_,_,_,_,_,_,ub,eq⟩ :=
    geometryFromData_vector S K c0 c1 L hc0 hN hd hL h1 h2
      5242874 1048575 28 5 0 1 1 1 (by decide) (by decide) (by decide) (by decide)
      Window.lower window.upper (by simpa using window.gapLo) (by omega)
  subst x
  let j : Fin 7 := ⟨br.odeCase,ho⟩
  have T := containment br.rGt br.vCancel ⟨br.q1Case,hq⟩ j
  refine ⟨j, fun r hr => (ub r (mem_of_contained T.1 hr)).2,
    fun r hr => (eq r (mem_of_contained T.2 hr)).2⟩

open BetaKernel6410

def liftForm (offset : ℕ) (r : SparseRow) : LinearForm :=
  (0, -(BASE_DEN * r.rhsNum)) :: (r.entries.map fun (j,c) => (offset+j, r.rhsDen*c))

private theorem lift_eval (offset : ℕ) (r : SparseRow) (y : Fin 49 → ℚ) (x : ℕ → ℚ)
    (one : x 0 = 1) (coord : ∀ j : Fin 49, x (offset+j.val) = y j)
    (valid : ∀ t ∈ r.entries, t.1 < 49) :
    eval x (liftForm offset r) = (r.rhsDen : ℚ) * evalRow y r - (BASE_DEN : ℚ)*r.rhsNum := by
  have tail (es : List (ℕ × ℤ)) (ok : ∀ t ∈ es, t.1 < 49) :
      eval x (es.map fun (j,c) => (offset+j, r.rhsDen*c)) =
      (r.rhsDen : ℚ) * evalRow y ⟨es,0,1⟩ := by
    induction es with
    | nil => simp [BetaKernel6410.eval, evalRow]
    | cons e es ih =>
      rcases e with ⟨j,c⟩
      have hj : j < 49 := ok (j,c) (by simp)
      have ih' := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
      change ((r.rhsDen*c : ℤ):ℚ) * x (offset+j) + BetaKernel6410.eval x (es.map fun (j,c) => (offset+j, r.rhsDen*c)) = _
      rw [show x (offset+j) = y ⟨j,hj⟩ from coord ⟨j,hj⟩, ih']
      simp only [evalRow, List.map_cons, List.sum_cons, dif_pos hj, Int.cast_mul]
      ring
  change ((-(BASE_DEN*r.rhsNum) : ℤ):ℚ) * x 0 + BetaKernel6410.eval x (r.entries.map fun (j,c) => (offset+j, r.rhsDen*c)) = _
  rw [one, tail r.entries valid]
  simp only [mul_one, Int.cast_neg, Int.cast_mul, evalRow]
  ring

def liftedRow (offset : ℕ) (r : SparseRow) (eq : Bool) : Row := ⟨liftForm offset r,eq⟩

theorem lift_le (offset : ℕ) (r : SparseRow) (y : Fin 49 → ℚ) (x : ℕ → ℚ)
    (one : x 0 = 1) (coord : ∀ j : Fin 49, x (offset+j.val) = y j)
    (valid : ∀ t ∈ r.entries, t.1 < 49) (den : 0 < r.rhsDen) (h : RowSatLe y r) :
    (liftedRow offset r false).Holds x := by
  change eval x (liftForm offset r) ≤ 0
  rw [lift_eval offset r y x one coord valid]
  have d : (0:ℚ) < r.rhsDen := by exact_mod_cast den
  exact sub_nonpos.mpr (by simpa [mul_comm] using (le_div_iff₀ d).mp h)

theorem lift_eq (offset : ℕ) (r : SparseRow) (y : Fin 49 → ℚ) (x : ℕ → ℚ)
    (one : x 0 = 1) (coord : ∀ j : Fin 49, x (offset+j.val) = y j)
    (valid : ∀ t ∈ r.entries, t.1 < 49) (den : 0 < r.rhsDen) (h : RowSatEq y r) :
    (liftedRow offset r true).Holds x := by
  change eval x (liftForm offset r) = 0
  rw [lift_eval offset r y x one coord valid]
  have d : (r.rhsDen:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt den)
  exact sub_eq_zero.mpr (by simpa [mul_comm] using (eq_div_iff d).mp h)

end ProximityPrize.SubmissionBinaryLower.B6415Ode
