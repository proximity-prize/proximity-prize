import ProximityPrize.SubmissionLower.Z6970H2307PointCompact
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

/-! Nat-only evaluator for the gate quote `G` (sign-split polynomial rays), with bridge to `G`. -/
namespace Height2307GateFast
open K1_13 (Shape)
open Low6969GateCell ExpandedGate6970.Numeric Low6969GateBilinear Height2307GateDispatch

def cdN (p m n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.div (Nat.sub (Nat.add (Nat.sub (Nat.mul 10000000 p) (Nat.mul 10000000 m)) n) 1) n

theorem cd_sub (p m n : ℕ) : cd ((p : ℤ) - (m : ℤ)) (n : ℤ) = cdN p m n := by
  unfold cd cdN
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : ¬ ((n : ℤ) ≤ 0) := by omega
    have h2 : (((DEN : ℤ) * ((p : ℤ) - (m : ℤ))).toNat) = 10000000 * p - 10000000 * m := by
      unfold DEN; omega
    rw [if_neg h1, if_neg hn, h2, Int.toNat_natCast]
    rfl

def tP00 (B J t : ℕ) : ℕ := 0
def tM00 (B J t : ℕ) : ℕ := 0
def tP01 (B J t : ℕ) : ℕ := (Nat.add (Nat.add 3840 (Nat.mul t 102464778238080)) (Nat.mul J (Nat.mul t 102465290401920)))
def tM01 (B J t : ℕ) : ℕ := (Nat.add (Nat.mul t (Nat.mul t 153697935602880)) (Nat.mul J 68309596077120))
def tP02 (B J t : ℕ) : ℕ := (Nat.add 68309852171520 (Nat.mul J (Nat.mul J 51232645200960)))
def tM02 (B J t : ℕ) : ℕ := (Nat.mul J 102464009993280)
def tP10 (B J t : ℕ) : ℕ := (Nat.add (Nat.add 3840 (Nat.mul t 102464778238080)) (Nat.mul J (Nat.mul t 102465290401920)))
def tM10 (B J t : ℕ) : ℕ := (Nat.add (Nat.mul t (Nat.mul t 153697935602880)) (Nat.mul J 68309596077120))
def tP11 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul t 102464778238080) (Nat.mul J (Nat.mul t 51232645200960))) (Nat.mul B (Nat.mul t 102465290401920)))
def tM11 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add 17077463037120 (Nat.mul t (Nat.mul t 128081613002400))) (Nat.mul J 34154798038560)) (Nat.mul B 68309596077120))
def tP12 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul t 204929556476160) (Nat.mul J (Nat.mul t 204930580803840))) (Nat.mul B (Nat.mul J 102465290401920)))
def tM12 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add 17077463031360 (Nat.mul t (Nat.mul t 307395871205760))) (Nat.mul J (Nat.add 102464394115680 (Nat.mul J 25616322600480)))) (Nat.mul B 102464009993280))
def tP20 (B J t : ℕ) : ℕ := (Nat.add 68309852171520 (Nat.mul J (Nat.mul J 51232645200960)))
def tM20 (B J t : ℕ) : ℕ := (Nat.mul J 102464009993280)
def tP21 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul t 204929556476160) (Nat.mul J (Nat.mul t 204930580803840))) (Nat.mul B (Nat.mul J 102465290401920)))
def tM21 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add 17077463031360 (Nat.mul t (Nat.mul t 307395871205760))) (Nat.mul J (Nat.add 102464394115680 (Nat.mul J 25616322600480)))) (Nat.mul B 102464009993280))
def tP22 (B J t : ℕ) : ℕ := (Nat.add (Nat.add 85387315225920 (Nat.mul J (Nat.mul J 25616322600480))) (Nat.mul B (Nat.mul J 307395871205760)))
def tM22 (B J t : ℕ) : ℕ := (Nat.add (Nat.mul J 102463625870880) (Nat.mul B 307392029979840))

theorem kT_val : kT = 133375 := by decide

theorem bent1 (p : Shape) (h : 2 ≤ p.t) : (Low6969Prices.bentLift kT p).2 = 133376 := by
  have hk := kT_val
  unfold Low6969Prices.bentLift
  simp only [hk]
  omega

theorem bent2 (p : Shape) (h : 2 ≤ p.t) : (Low6969Prices.bentLift (kT + 1) p).2 = 133377 := by
  have hk := kT_val
  unfold Low6969Prices.bentLift
  simp only [hk]
  omega

theorem rayT00_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 0 0) = (tP00 B J t : ℤ) - (tM00 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP00, tM00, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT01_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 0 1) = (tP01 B J t : ℤ) - (tM01 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP01, tM01, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT02_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 0 2) = (tP02 B J t : ℤ) - (tM02 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP02, tM02, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT10_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 1 0) = (tP10 B J t : ℤ) - (tM10 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP10, tM10, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT11_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 1 1) = (tP11 B J t : ℤ) - (tM11 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP11, tM11, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT12_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 1 2) = (tP12 B J t : ℤ) - (tM12 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP12, tM12, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT20_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 2 0) = (tP20 B J t : ℤ) - (tM20 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP20, tM20, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT21_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 2 1) = (tP21 B J t : ℤ) - (tM21 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP21, tM21, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT22_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 2 2) = (tP22 B J t : ℤ) - (tM22 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP22, tM22, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT_tp (p : Shape) (h : 2 ≤ p.t) :
    tpOf p kT (Low6969Prices.bentLift kT p).2 (Low6969Prices.bentLift (kT + 1) p).2 =
      ⟨((p.b - 1 : ℕ) : ℤ), ((p.j - 2 : ℕ) : ℤ), (p.t : ℤ), 133375, 133376, 133377⟩ := by
  rw [bent1 p h, bent2 p h, kT_val]
  simp [tpOf]

theorem rayT00_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 0 0 = (tP00 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM00 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT00_core _ _ _

theorem rayT01_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 0 1 = (tP01 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM01 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT01_core _ _ _

theorem rayT02_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 0 2 = (tP02 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM02 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT02_core _ _ _

theorem rayT10_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 1 0 = (tP10 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM10 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT10_core _ _ _

theorem rayT11_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 1 1 = (tP11 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM11 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT11_core _ _ _

theorem rayT12_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 1 2 = (tP12 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM12 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT12_core _ _ _

theorem rayT20_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 2 0 = (tP20 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM20 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT20_core _ _ _

theorem rayT21_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 2 1 = (tP21 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM21 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT21_core _ _ _

theorem rayT22_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 2 2 = (tP22 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM22 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT22_core _ _ _

def oP00 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0
def oM00 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0
def oP01 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z3 (Nat.mul w2 16)) (Nat.mul z2 (Nat.mul w3 16)))
def oM01 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z3 (Nat.mul w3 48))
def oP02 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z2 (Nat.mul w2 16))
def oM02 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0
def oP10 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z3 (Nat.mul w2 16)) (Nat.mul z2 (Nat.mul w3 16)))
def oM10 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z3 (Nat.mul w3 48))
def oP11 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul z3 (Nat.add (Nat.mul w2 8) (Nat.mul w1 16))) (Nat.mul z2 (Nat.mul w3 8))) (Nat.mul z1 (Nat.mul w3 16)))
def oM11 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z3 (Nat.mul w3 40))
def oP12 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul z3 (Nat.mul w2 32)) (Nat.mul z2 (Nat.add (Nat.mul w3 32) (Nat.mul w1 16)))) (Nat.mul z1 (Nat.mul w2 16)))
def oM12 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z3 (Nat.mul w3 96)) (Nat.mul z2 (Nat.mul w2 8)))
def oP20 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z2 (Nat.mul w2 16))
def oM20 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0
def oP21 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul z3 (Nat.mul w2 32)) (Nat.mul z2 (Nat.add (Nat.mul w3 32) (Nat.mul w1 16)))) (Nat.mul z1 (Nat.mul w2 16)))
def oM21 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z3 (Nat.mul w3 96)) (Nat.mul z2 (Nat.mul w2 8)))
def oP22 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z2 (Nat.add (Nat.mul w2 8) (Nat.mul w1 48))) (Nat.mul z1 (Nat.mul w2 48)))
def oM22 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0

theorem rayO00_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 0 0) =
      (oP00 z1 z2 z3 w1 w2 w3 : ℤ) - (oM00 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP00, oM00, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO01_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 0 1) =
      (oP01 z1 z2 z3 w1 w2 w3 : ℤ) - (oM01 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP01, oM01, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO02_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 0 2) =
      (oP02 z1 z2 z3 w1 w2 w3 : ℤ) - (oM02 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP02, oM02, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO10_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 1 0) =
      (oP10 z1 z2 z3 w1 w2 w3 : ℤ) - (oM10 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP10, oM10, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO11_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 1 1) =
      (oP11 z1 z2 z3 w1 w2 w3 : ℤ) - (oM11 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP11, oM11, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO12_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 1 2) =
      (oP12 z1 z2 z3 w1 w2 w3 : ℤ) - (oM12 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP12, oM12, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO20_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 2 0) =
      (oP20 z1 z2 z3 w1 w2 w3 : ℤ) - (oM20 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP20, oM20, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO21_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 2 1) =
      (oP21 z1 z2 z3 w1 w2 w3 : ℤ) - (oM21 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP21, oM21, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO22_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 2 2) =
      (oP22 z1 z2 z3 w1 w2 w3 : ℤ) - (oM22 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP22, oM22, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)
theorem rayO00_eq (x : Shape) :
    rayO x 0 0 =
      (oP00 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM00 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO00_core _ _ _ _ _ _

theorem rayO01_eq (x : Shape) :
    rayO x 0 1 =
      (oP01 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM01 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO01_core _ _ _ _ _ _

theorem rayO02_eq (x : Shape) :
    rayO x 0 2 =
      (oP02 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM02 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO02_core _ _ _ _ _ _

theorem rayO10_eq (x : Shape) :
    rayO x 1 0 =
      (oP10 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM10 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO10_core _ _ _ _ _ _

theorem rayO11_eq (x : Shape) :
    rayO x 1 1 =
      (oP11 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM11 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO11_core _ _ _ _ _ _

theorem rayO12_eq (x : Shape) :
    rayO x 1 2 =
      (oP12 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM12 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO12_core _ _ _ _ _ _

theorem rayO20_eq (x : Shape) :
    rayO x 2 0 =
      (oP20 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM20 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO20_core _ _ _ _ _ _

theorem rayO21_eq (x : Shape) :
    rayO x 2 1 =
      (oP21 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM21 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO21_core _ _ _ _ _ _

theorem rayO22_eq (x : Shape) :
    rayO x 2 2 =
      (oP22 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM22 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO22_core _ _ _ _ _ _

def numTcore (B J t m00 m01 m02 m11 m12 m22 : ℕ) : ℕ :=
  (max (max (max (max (max (max (max (max (max 0 (cdN (tP00 B J t) (tM00 B J t) m00)) (cdN (tP01 B J t) (tM01 B J t) m01)) (cdN (tP02 B J t) (tM02 B J t) m02)) (cdN (tP10 B J t) (tM10 B J t) m01)) (cdN (tP11 B J t) (tM11 B J t) m11)) (cdN (tP12 B J t) (tM12 B J t) m12)) (cdN (tP20 B J t) (tM20 B J t) m02)) (cdN (tP21 B J t) (tM21 B J t) m12)) (cdN (tP22 B J t) (tM22 B J t) m22))

def numTF (G : Gt) (x : Shape) : ℕ :=
  if 2 ≤ x.t then numTcore (x.b - 1) (x.j - 2) x.t G.m00 G.m01 G.m02 G.m11 G.m12 G.m22 else numT G x

def numOcore (z1 z2 z3 w1 w2 w3 m00 m01 m02 m11 m12 m22 : ℕ) : ℕ :=
  (max (max (max (max (max (max (max (max (max 0 (cdN (oP00 z1 z2 z3 w1 w2 w3) (oM00 z1 z2 z3 w1 w2 w3) m00)) (cdN (oP01 z1 z2 z3 w1 w2 w3) (oM01 z1 z2 z3 w1 w2 w3) m01)) (cdN (oP02 z1 z2 z3 w1 w2 w3) (oM02 z1 z2 z3 w1 w2 w3) m02)) (cdN (oP10 z1 z2 z3 w1 w2 w3) (oM10 z1 z2 z3 w1 w2 w3) m01)) (cdN (oP11 z1 z2 z3 w1 w2 w3) (oM11 z1 z2 z3 w1 w2 w3) m11)) (cdN (oP12 z1 z2 z3 w1 w2 w3) (oM12 z1 z2 z3 w1 w2 w3) m12)) (cdN (oP20 z1 z2 z3 w1 w2 w3) (oM20 z1 z2 z3 w1 w2 w3) m02)) (cdN (oP21 z1 z2 z3 w1 w2 w3) (oM21 z1 z2 z3 w1 w2 w3) m12)) (cdN (oP22 z1 z2 z3 w1 w2 w3) (oM22 z1 z2 z3 w1 w2 w3) m22))

def numOF (G : Gt) (x : Shape) : ℕ :=
  numOcore (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
    (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
    (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t
    G.m00 G.m01 G.m02 G.m11 G.m12 G.m22

def quoteF (G : Gt) (x : Shape) : ℕ :=
  Ax (if G.lift then numOF G x else numTF G x) G.A

theorem mat00 (G : Gt) : Gt.mat G 0 0 = (G.m00 : ℤ) := rfl
theorem mat01 (G : Gt) : Gt.mat G 0 1 = (G.m01 : ℤ) := rfl
theorem mat02 (G : Gt) : Gt.mat G 0 2 = (G.m02 : ℤ) := rfl
theorem mat10 (G : Gt) : Gt.mat G 1 0 = (G.m01 : ℤ) := rfl
theorem mat11 (G : Gt) : Gt.mat G 1 1 = (G.m11 : ℤ) := rfl
theorem mat12 (G : Gt) : Gt.mat G 1 2 = (G.m12 : ℤ) := rfl
theorem mat20 (G : Gt) : Gt.mat G 2 0 = (G.m02 : ℤ) := rfl
theorem mat21 (G : Gt) : Gt.mat G 2 1 = (G.m12 : ℤ) := rfl
theorem mat22 (G : Gt) : Gt.mat G 2 2 = (G.m22 : ℤ) := rfl

theorem thNum_unfold (rx rh : Fin 3 → Fin 3 → ℤ) :
    thNum rx rh = List.foldl max 0 [cd (rx 0 0) (rh 0 0), cd (rx 0 1) (rh 0 1), cd (rx 0 2) (rh 0 2),
      cd (rx 1 0) (rh 1 0), cd (rx 1 1) (rh 1 1), cd (rx 1 2) (rh 1 2),
      cd (rx 2 0) (rh 2 0), cd (rx 2 1) (rh 2 1), cd (rx 2 2) (rh 2 2)] := by
  rfl

theorem numTF_eq (G : Gt) (x : Shape) : numTF G x = numT G x := by
  unfold numTF
  split
  · next h =>
    unfold numT
    rw [thNum_unfold]
    simp only [rayT00_eq x h, mat00, rayT01_eq x h, mat01, rayT02_eq x h, mat02, rayT10_eq x h, mat10, rayT11_eq x h, mat11, rayT12_eq x h, mat12, rayT20_eq x h, mat20, rayT21_eq x h, mat21, rayT22_eq x h, mat22, cd_sub]
    rfl
  · rfl

theorem numOF_eq (G : Gt) (x : Shape) : numOF G x = numO G x := by
  unfold numOF numO
  rw [thNum_unfold]
  simp only [rayO00_eq x, mat00, rayO01_eq x, mat01, rayO02_eq x, mat02, rayO10_eq x, mat10, rayO11_eq x, mat11, rayO12_eq x, mat12, rayO20_eq x, mat20, rayO21_eq x, mat21, rayO22_eq x, mat22, cd_sub]
  rfl

theorem quoteF_eq (G : Gt) (x : Shape) : quoteF G x = quote G x := by
  unfold quoteF quote
  rw [numOF_eq, numTF_eq]

def GF (x : Shape) : ℕ :=
  match select x with
  | none => 0
  | some i => quoteF (data i) x

theorem GF_eq : GF = G := by
  funext x
  unfold GF G
  cases h : select x with
  | none => simp only [h]
  | some i => simp only [h, quoteF_eq]

end Height2307GateFast
