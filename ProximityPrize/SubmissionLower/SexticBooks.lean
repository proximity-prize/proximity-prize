import ProximityPrize.SubmissionLower.SexticSupply
import ProximityPrize.SubmissionLower.SexticGrid0
import ProximityPrize.SubmissionLower.SexticGrid1
import ProximityPrize.SubmissionLower.SexticGrid2
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 6500000
set_option maxRecDepth 34000
namespace Iris71.Geo.Radial.Sextic.Catalog
open Atlas71.Physical.Mixed.Numeric
open Iris71.Geo.Radial.Quintic (drift depthTail)
private def letP {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)

private theorem letP_eq {α : Type} (n : ℕ) (k : ℕ → α) : letP n k = k n := by
  cases n <;> rfl

private def jets6Fast (d w : ℕ) : ℕ :=
  match Nat.ble (Nat.mul 2 d) w with
  | true => Nat.mul (Nat.mul d (Nat.add d 1)) (Nat.add d 2)
  | false =>
    letP (Nat.div (Nat.add w 1) 2) fun w1 =>
    letP (Nat.div (Nat.add w 2) 2) fun w2 =>
    letP (Nat.mul (Nat.mul (Nat.mul 3 w1) w2) (Nat.sub (Nat.add (Nat.mul 2 d) 1) w)) fun body =>
    letP (Nat.sub (Nat.sub w d) 1) fun r =>
    Nat.add body (Nat.mul (Nat.mul r (Nat.add r 1)) (Nat.add r 2))

private theorem jets6Fast_eq (d w : ℕ) : jets6Fast d w = Iris71.Geo.Radial.jets6 d w := by
  unfold jets6Fast Iris71.Geo.Radial.jets6 Iris71.Geo.Radial.three
  cases h : Nat.ble (Nat.mul 2 d) w with
  | true =>
    have hle : 2 * d ≤ w := Nat.ble_eq.mp h
    simp only [hle, ↓reduceIte]; rfl
  | false =>
    have hgt : ¬(2 * d ≤ w) := fun hle => by have h' : Nat.ble (Nat.mul 2 d) w = true := Nat.ble_eq.mpr hle; rw [h'] at h; cases h
    simp only [hgt, ↓reduceIte, letP_eq]; rfl

private def axisTripleLoop (D1 W1 x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, u, v, z => (u, v, z)
  | n + 1, i1, u, v, z =>
    letP (jets6Fast (Nat.sub D1 (Nat.mul x i1)) (Nat.sub W1 i1)) fun j =>
    letP (Nat.mul j i1) fun ji =>
    letP (Nat.add u j) fun u' =>
    letP (Nat.add v ji) fun v' =>
    letP (Nat.add z (Nat.mul ji i1)) fun z' =>
    axisTripleLoop D1 W1 x n (Nat.add i1 1) u' v' z'

private def axisTripleBlock (D1 W1 x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, u, v, z => (u, v, z)
  | k + 1, i1, u, v, z =>
    match axisTripleLoop D1 W1 x 256 i1 u v z with
    | (u', v', z') => axisTripleBlock D1 W1 x k (Nat.add i1 256) u' v' z'

private def axisTripleFast (D W x n : ℕ) : ℕ × ℕ × ℕ :=
  let q := Nat.div n 256
  let rem := Nat.mod n 256
  match axisTripleBlock (Nat.add D 1) (Nat.add W 1) x q 1 0 0 0 with
  | (u', v', z') =>
    axisTripleLoop (Nat.add D 1) (Nat.add W 1) x rem (Nat.add (Nat.mul 256 q) 1) u' v' z'

private theorem axisTripleLoop_eq (D W x : ℕ) :
    ∀ n k u v z,
      axisTripleLoop (D + 1) (W + 1) x n (k + 1) u v z =
        (u + ∑ i ∈ Finset.range n, Iris71.Geo.Radial.jets6 (D + 1 - x * (k + i + 1)) (W + 1 - (k + i + 1)),
         v + ∑ i ∈ Finset.range n, Iris71.Geo.Radial.jets6 (D + 1 - x * (k + i + 1)) (W + 1 - (k + i + 1)) * (k + i + 1),
         z + ∑ i ∈ Finset.range n, Iris71.Geo.Radial.jets6 (D + 1 - x * (k + i + 1)) (W + 1 - (k + i + 1)) * (k + i + 1) * (k + i + 1))
  | 0, _, u, v, z => by simp [axisTripleLoop]
  | n + 1, k, u, v, z => by
    unfold axisTripleLoop
    simp only [letP_eq, jets6Fast_eq]
    have hstep :
        axisTripleLoop (D + 1) (W + 1) x n (Nat.add (k + 1) 1)
          (Nat.add u (Iris71.Geo.Radial.jets6 (Nat.sub (D + 1) (Nat.mul x (k + 1))) (Nat.sub (W + 1) (k + 1))))
          (Nat.add v (Nat.mul (Iris71.Geo.Radial.jets6 (Nat.sub (D + 1) (Nat.mul x (k + 1))) (Nat.sub (W + 1) (k + 1))) (k + 1)))
          (Nat.add z (Nat.mul (Nat.mul (Iris71.Geo.Radial.jets6 (Nat.sub (D + 1) (Nat.mul x (k + 1))) (Nat.sub (W + 1) (k + 1))) (k + 1)) (k + 1))) =
        axisTripleLoop (D + 1) (W + 1) x n ((k + 1) + 1)
          (u + Iris71.Geo.Radial.jets6 (D + 1 - x * (k + 1)) (W + 1 - (k + 1)))
          (v + Iris71.Geo.Radial.jets6 (D + 1 - x * (k + 1)) (W + 1 - (k + 1)) * (k + 1))
          (z + Iris71.Geo.Radial.jets6 (D + 1 - x * (k + 1)) (W + 1 - (k + 1)) * (k + 1) * (k + 1)) := rfl
    rw [hstep, axisTripleLoop_eq D W x n (k + 1)]
    have hs1 : ∀ i, k + 1 + i + 1 = k + (i + 1) + 1 := fun i => by omega
    simp only [Finset.sum_range_succ', Nat.add_zero, hs1]
    simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩

private theorem axisTripleBlock_eq (D W x : ℕ) :
    ∀ q k u v z,
      axisTripleBlock (D + 1) (W + 1) x q (k + 1) u v z =
        (u + ∑ i ∈ Finset.range (256 * q), Iris71.Geo.Radial.jets6 (D + 1 - x * (k + i + 1)) (W + 1 - (k + i + 1)),
         v + ∑ i ∈ Finset.range (256 * q), Iris71.Geo.Radial.jets6 (D + 1 - x * (k + i + 1)) (W + 1 - (k + i + 1)) * (k + i + 1),
         z + ∑ i ∈ Finset.range (256 * q), Iris71.Geo.Radial.jets6 (D + 1 - x * (k + i + 1)) (W + 1 - (k + i + 1)) * (k + i + 1) * (k + i + 1))
  | 0, _, u, v, z => by simp [axisTripleBlock]
  | q + 1, k, u, v, z => by
    unfold axisTripleBlock
    rw [axisTripleLoop_eq D W x 256 k u v z]
    dsimp only
    have hk : Nat.add (k + 1) 256 = (k + 256) + 1 := by change k + 1 + 256 = (k + 256) + 1; omega
    rw [hk, axisTripleBlock_eq D W x q (k + 256)]
    have hmul : 256 * (q + 1) = 256 + 256 * q := by omega
    have hidx : ∀ i, k + 256 + i + 1 = k + (256 + i) + 1 := fun i => by omega
    rw [hmul]
    simp only [Finset.sum_range_add, hidx]
    simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩

private theorem axisTripleFast_eq (D W x n : ℕ) :
    axisTripleFast D W x n =
      (∑ i ∈ Finset.range n, Iris71.Geo.Radial.jets6 (D + 1 - x * (i + 1)) (W + 1 - (i + 1)),
       ∑ i ∈ Finset.range n, Iris71.Geo.Radial.jets6 (D + 1 - x * (i + 1)) (W + 1 - (i + 1)) * (i + 1),
       ∑ i ∈ Finset.range n, Iris71.Geo.Radial.jets6 (D + 1 - x * (i + 1)) (W + 1 - (i + 1)) * (i + 1) * (i + 1)) := by
  unfold axisTripleFast
  have hb := axisTripleBlock_eq D W x (Nat.div n 256) 0 0 0 0
  change match axisTripleBlock (D + 1) (W + 1) x (Nat.div n 256) (0 + 1) 0 0 0 with
    | (u', v', z') => axisTripleLoop (D + 1) (W + 1) x (Nat.mod n 256) (256 * Nat.div n 256 + 1) u' v' z' = _
  rw [hb]
  dsimp only
  rw [axisTripleLoop_eq D W x (Nat.mod n 256) (256 * Nat.div n 256)]
  have hdm : 256 * Nat.div n 256 + Nat.mod n 256 = n := Nat.div_add_mod n 256
  simp only [Nat.zero_add]
  rw [← Finset.sum_range_add, ← Finset.sum_range_add, ← Finset.sum_range_add, hdm]

private theorem calcDrift6 {D W n U V Z₂ : ℕ}
    (ht : axisTripleFast D W 6 n = (U, V, Z₂))
    {A B a b F : ℕ} (ha : a * n ≤ A) (hb : b * n ≤ B)
    (hf : F + V * (a * B + A * b) = U * (A * B) + Z₂ * (a * b)) :
    drift D W A B 6 a b n = F := by
  rw [axisTripleFast_eq] at ht
  have hU : ∑ i ∈ Finset.range n, Iris71.Geo.Radial.jets6 (D + 1 - 6 * (i + 1)) (W + 1 - (i + 1)) = U :=
    congrArg Prod.fst ht
  have hV : ∑ i ∈ Finset.range n, Iris71.Geo.Radial.jets6 (D + 1 - 6 * (i + 1)) (W + 1 - (i + 1)) * (i + 1) = V :=
    congrArg (fun p => p.2.1) ht
  have hZ : ∑ i ∈ Finset.range n, Iris71.Geo.Radial.jets6 (D + 1 - 6 * (i + 1)) (W + 1 - (i + 1)) * (i + 1) * (i + 1) = Z₂ :=
    congrArg (fun p => p.2.2) ht
  suffices h : drift D W A B 6 a b n + V * (a * B + A * b) = F + V * (a * B + A * b) from Nat.add_right_cancel h
  rw [hf, ← hU, ← hV, ← hZ]
  unfold drift
  simp only [Iris71.Geo.Radial.Quintic.blocks_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i + 1 ≤ n := Finset.mem_range.mp hi
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le ((Nat.mul_le_mul_left a hi').trans ha)
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le ((Nat.mul_le_mul_left b hi').trans hb)
  rw [hx, hy, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  ring

private def depthTailLoop (D1 W1 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, j1, acc =>
    letP (Nat.add acc (jets6Fast (Nat.sub D1 j1) (Nat.sub W1 (Nat.mul 2 j1)))) fun acc' =>
    depthTailLoop D1 W1 n (Nat.add j1 1) acc'

private def depthTailBlock (D1 W1 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, j1, acc =>
    letP (depthTailLoop D1 W1 256 j1 acc) fun acc' =>
    depthTailBlock D1 W1 k (Nat.add j1 256) acc'

private def depthTailFast (D W : ℕ) : ℕ :=
  let n := match Nat.ble D (Nat.div W 2) with | true => D | false => Nat.div W 2
  let q := Nat.div n 256
  let rem := Nat.mod n 256
  letP (depthTailBlock (Nat.add D 1) (Nat.add W 1) q 1 0) fun acc =>
  depthTailLoop (Nat.add D 1) (Nat.add W 1) rem (Nat.add (Nat.mul 256 q) 1) acc

private theorem depthTailLoop_eq (D W : ℕ) :
    ∀ n k acc,
      depthTailLoop (D + 1) (W + 1) n (k + 1) acc =
        acc + ∑ j ∈ Finset.range n, Iris71.Geo.Radial.jets6 (D + 1 - (k + j + 1)) (W + 1 - 2 * (k + j + 1))
  | 0, _, acc => by simp [depthTailLoop]
  | n + 1, k, acc => by
    unfold depthTailLoop
    simp only [letP_eq, jets6Fast_eq]
    have hstep :
        depthTailLoop (D + 1) (W + 1) n (Nat.add (k + 1) 1)
          (Nat.add acc (Iris71.Geo.Radial.jets6 (Nat.sub (D + 1) (k + 1)) (Nat.sub (W + 1) (Nat.mul 2 (k + 1))))) =
        depthTailLoop (D + 1) (W + 1) n ((k + 1) + 1)
          (acc + Iris71.Geo.Radial.jets6 (D + 1 - (k + 1)) (W + 1 - 2 * (k + 1))) := rfl
    rw [hstep, depthTailLoop_eq D W n (k + 1)]
    have hs1 : ∀ j, k + 1 + j + 1 = k + (j + 1) + 1 := fun j => by omega
    simp only [Finset.sum_range_succ', Nat.add_zero, hs1]
    omega

private theorem depthTailBlock_eq (D W : ℕ) :
    ∀ q k acc,
      depthTailBlock (D + 1) (W + 1) q (k + 1) acc =
        acc + ∑ j ∈ Finset.range (256 * q), Iris71.Geo.Radial.jets6 (D + 1 - (k + j + 1)) (W + 1 - 2 * (k + j + 1))
  | 0, _, acc => by simp [depthTailBlock]
  | q + 1, k, acc => by
    unfold depthTailBlock
    simp only [letP_eq]
    rw [depthTailLoop_eq D W 256 k acc]
    have hk : Nat.add (k + 1) 256 = (k + 256) + 1 := by change k + 1 + 256 = (k + 256) + 1; omega
    rw [hk, depthTailBlock_eq D W q (k + 256)]
    have hmul : 256 * (q + 1) = 256 + 256 * q := by omega
    have hidx : ∀ j, k + 256 + j + 1 = k + (256 + j) + 1 := fun j => by omega
    rw [hmul]
    simp only [Finset.sum_range_add, hidx]
    omega

private theorem depthTailFast_eq (D W : ℕ) : depthTailFast D W = depthTail D W := by
  unfold depthTailFast depthTail
  simp only [letP_eq, Iris71.Geo.Radial.Quintic.blocks_eq]
  have hmin : (match Nat.ble D (Nat.div W 2) with | true => D | false => Nat.div W 2) = min D (W / 2) := by
    cases h : Nat.ble D (Nat.div W 2) with
    | true => exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm
    | false =>
      have hgt : ¬(D ≤ W / 2) := fun hle => by have h' : Nat.ble D (Nat.div W 2) = true := Nat.ble_eq.mpr hle; rw [h'] at h; cases h
      exact (Nat.min_eq_right (Nat.le_of_not_ge hgt)).symm
  rw [hmin]
  generalize min D (W / 2) = n
  have hb := depthTailBlock_eq D W (Nat.div n 256) 0 0
  change depthTailLoop (D + 1) (W + 1) (Nat.mod n 256) (256 * Nat.div n 256 + 1)
    (depthTailBlock (D + 1) (W + 1) (Nat.div n 256) (0 + 1) 0) = _
  rw [hb, depthTailLoop_eq D W (Nat.mod n 256) (256 * Nat.div n 256)]
  have hdm : 256 * Nat.div n 256 + Nat.mod n 256 = n := Nat.div_add_mod n 256
  simp only [Nat.zero_add]
  rw [← Finset.sum_range_add, hdm]

private theorem axis6_88021 :
    axisTripleFast 88021 28892 6 14671 = (448373046459551118, 1656942196311316200510, 9804195937650384044607582) := by
  decide +kernel
private theorem axis6_75000 :
    axisTripleFast 75000 24618 6 12501 = (236344704312447768, 744215124904388959266, 3752147323585885782858966) := by
  decide +kernel
private theorem axis6_52000 :
    axisTripleFast 52000 17068 6 8667 = (54614512246709880, 119242447687213847628, 416830449774195837396972) := by
  decide +kernel
private theorem axis6_37000 :
    axisTripleFast 37000 12145 6 6167 = (14000992671822720, 21753048919815652818, 54107137762816509036222) := by
  decide +kernel
theorem tail88021 : depthTail 88021 28892 = 443663901883923216 := (depthTailFast_eq 88021 28892).symm.trans (by decide +kernel)
theorem drift0 : drift 88021 28892 2091702233 493000 6 1 1 14671 = 458899774170469569836956871980752 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b0 : Book := ⟨Grid.plan0,x88021_64486,4817,2091702233,1,900,1008,883,0,760,458899774170469569836956871980752,443663901883923216,325556009307531357613317108⟩
theorem c0 : b0.Checked := ⟨valid88021_64486,Grid.audit0.audit,drift0,tail88021,by decide +kernel⟩
theorem drift1 : drift 88021 28892 2091702233 471750 6 1 2 14671 = 435504402814661188516946596689504 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b1 : Book := ⟨Grid.plan1,x88021_64486,4817,2091702233,1,900,1008,883,0,760,435504402814661188516946596689504,443663901883923216,299228754089749991067493140⟩
theorem c1 : b1.Checked := ⟨valid88021_64486,Grid.audit1.audit,drift1,tail88021,by decide +kernel⟩
theorem drift2 : drift 88021 28892 2091702233 450500 6 1 3 14671 = 412109031458852807196936321398256 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b2 : Book := ⟨Grid.plan2,x88021_64486,4817,2091702233,1,900,1008,883,0,760,412109031458852807196936321398256,443663901883923216,274886249084361432230081240⟩
theorem c2 : b2.Checked := ⟨valid88021_64486,Grid.audit2.audit,drift2,tail88021,by decide +kernel⟩
theorem drift3 : drift 88021 28892 2091702233 446250 6 1 4 14671 = 404657301277466837485420827835008 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b3 : Book := ⟨Grid.plan3,x88021_64486,4817,2091702233,1,900,1008,883,0,760,404657301277466837485420827835008,443663901883923216,275297128292323340061309024⟩
theorem c3 : b3.Checked := ⟨valid88021_64486,Grid.audit3.audit,drift3,tail88021,by decide +kernel⟩
theorem drift4 : drift 88021 28892 2091702233 442000 6 1 5 14671 = 397205571096080867773905334271760 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b4 : Book := ⟨Grid.plan4,x88021_64486,4817,2091702233,1,900,1008,883,0,760,397205571096080867773905334271760,443663901883923216,272221926659718008215327024⟩
theorem c4 : b4.Checked := ⟨valid88021_64486,Grid.audit4.audit,drift4,tail88021,by decide +kernel⟩
theorem drift5 : drift 88021 28892 2091702233 437750 6 1 6 14671 = 389753840914694898062389840708512 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b5 : Book := ⟨Grid.plan5,x88021_64486,4817,2091702233,1,900,1008,883,0,760,389753840914694898062389840708512,443663901883923216,268888505752410967208778640⟩
theorem c5 : b5.Checked := ⟨valid88021_64486,Grid.audit5.audit,drift5,tail88021,by decide +kernel⟩
theorem drift6 : drift 88021 28892 2091702233 433500 6 1 7 14671 = 382302110733308928350874347145264 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b6 : Book := ⟨Grid.plan6,x88021_64486,4817,2091702233,1,900,1008,883,0,760,382302110733308928350874347145264,443663901883923216,264834725071388726692619178⟩
theorem c6 : b6.Checked := ⟨valid88021_64486,Grid.audit6.audit,drift6,tail88021,by decide +kernel⟩
theorem drift7 : drift 88021 28892 2091702233 431375 6 1 8 14671 = 376843335698725760090420701298016 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b7 : Book := ⟨Grid.plan7,x88021_64486,4817,2091702233,1,900,1008,883,0,760,376843335698725760090420701298016,443663901883923216,291071977808674363850722239⟩
theorem c7 : b7.Checked := ⟨valid88021_64486,Grid.audit7.audit,drift7,tail88021,by decide +kernel⟩
theorem drift8 : drift 88021 28892 2091702233 429250 6 1 9 14671 = 371384560664142591829967055450768 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b8 : Book := ⟨Grid.plan8,x88021_64486,4817,2091702233,1,900,1008,883,0,760,371384560664142591829967055450768,443663901883923216,312248171864942899734182052⟩
theorem c8 : b8.Checked := ⟨valid88021_64486,Grid.audit8.audit,drift8,tail88021,by decide +kernel⟩
theorem drift9 : drift 88021 28892 2091702233 427125 6 1 10 14671 = 365925785629559423569513409603520 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b9 : Book := ⟨Grid.plan9,x88021_64486,4817,2091702233,1,900,1008,883,0,760,365925785629559423569513409603520,443663901883923216,338712465299020211315613132⟩
theorem c9 : b9.Checked := ⟨valid88021_64486,Grid.audit9.audit,drift9,tail88021,by decide +kernel⟩
theorem drift10 : drift 88021 28892 2091702233 425000 6 1 11 14671 = 360467010594976255309059763756272 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b10 : Book := ⟨Grid.plan10,x88021_64486,4817,2091702233,1,900,1008,883,0,760,360467010594976255309059763756272,443663901883923216,363390827548546186891487396⟩
theorem c10 : b10.Checked := ⟨valid88021_64486,Grid.audit10.audit,drift10,tail88021,by decide +kernel⟩
theorem drift11 : drift 88021 28892 2091702233 399500 6 1 12 14671 = 333085728945562271086925793033024 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b11 : Book := ⟨Grid.plan11,x88021_64486,4817,2091702233,1,900,1008,883,0,760,333085728945562271086925793033024,443663901883923216,336789432730544973532445120⟩
theorem c11 : b11.Checked := ⟨valid88021_64486,Grid.audit11.audit,drift11,tail88021,by decide +kernel⟩
theorem drift12 : drift 88021 28892 2091702233 374000 6 1 13 14671 = 305704447296148286864791822309776 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b12 : Book := ⟨Grid.plan12,x88021_64486,4817,2091702233,1,900,1008,883,0,760,305704447296148286864791822309776,443663901883923216,305650658377096683408643940⟩
theorem c12 : b12.Checked := ⟨valid88021_64486,Grid.audit12.audit,drift12,tail88021,by decide +kernel⟩
theorem drift13 : drift 88021 28892 2091702233 348500 6 1 14 14671 = 278323165646734302642657851586528 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b13 : Book := ⟨Grid.plan13,x88021_64486,4817,2091702233,1,900,1008,883,0,760,278323165646734302642657851586528,443663901883923216,270202934373580603269174864⟩
theorem c13 : b13.Checked := ⟨valid88021_64486,Grid.audit13.audit,drift13,tail88021,by decide +kernel⟩
theorem drift14 : drift 88021 28892 2091702233 323000 6 1 15 14671 = 250941883997320318420523880863280 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b14 : Book := ⟨Grid.plan14,x88021_64486,4817,2091702233,1,900,1008,883,0,760,250941883997320318420523880863280,443663901883923216,253843242561409936211207550⟩
theorem c14 : b14.Checked := ⟨valid88021_64486,Grid.audit14.audit,drift14,tail88021,by decide +kernel⟩
theorem drift15 : drift 88021 28892 2091702233 314500 6 1 16 14671 = 239504243522328745806884691868032 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b15 : Book := ⟨Grid.plan15,x88021_64486,4817,2091702233,1,900,1008,883,0,760,239504243522328745806884691868032,443663901883923216,254652468736516425324152448⟩
theorem c15 : b15.Checked := ⟨valid88021_64486,Grid.audit15.audit,drift15,tail88021,by decide +kernel⟩
theorem drift16 : drift 88021 28892 2091702233 345600 6 1 17 14671 = 265205908371285849645974523839184 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b16 : Book := ⟨Grid.plan16,x88021_64486,4817,2091702233,1,900,1008,883,0,760,265205908371285849645974523839184,443663901883923216,290473109525600218115337088⟩
theorem c16 : b16.Checked := ⟨valid88021_64486,Grid.audit16.audit,drift16,tail88021,by decide +kernel⟩
theorem drift17 : drift 88021 28892 2091702233 458500 6 1 18 14671 = 367624623106581381107115717301536 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b17 : Book := ⟨Grid.plan17,x88021_64486,4817,2091702233,1,900,1008,883,0,760,367624623106581381107115717301536,443663901883923216,455966377987919647198818816⟩
theorem c17 : b17.Checked := ⟨valid88021_64486,Grid.audit17.audit,drift17,tail88021,by decide +kernel⟩
theorem drift18 : drift 88021 28892 2091702233 482800 6 1 19 14671 = 386948831485769520302807636581488 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b18 : Book := ⟨Grid.plan18,x88021_64486,4817,2091702233,1,900,1008,883,0,760,386948831485769520302807636581488,443663901883923216,340347869762968787630544720⟩
theorem c18 : b18.Checked := ⟨valid88021_64486,Grid.audit18.audit,drift18,tail88021,by decide +kernel⟩
theorem drift19 : drift 88021 28892 2091702233 454400 6 1 21 14671 = 353381932336467816702773934373392 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b19 : Book := ⟨Grid.plan19,x88021_64486,4817,2091702233,1,900,1008,883,0,760,353381932336467816702773934373392,443663901883923216,306691584325258210935440736⟩
theorem c19 : b19.Checked := ⟨valid88021_64486,Grid.audit19.audit,drift19,tail88021,by decide +kernel⟩
theorem drift20 : drift 88021 28892 2091702233 454400 6 1 23 14671 = 346450292560907083083990338110896 := calcDrift6 axis6_88021 (by decide) (by decide) (by decide)
def b20 : Book := ⟨Grid.plan20,x88021_64486,4817,2091702233,1,900,1008,883,0,760,346450292560907083083990338110896,443663901883923216,314132149726666859791605000⟩
theorem c20 : b20.Checked := ⟨valid88021_64486,Grid.audit20.audit,drift20,tail88021,by decide +kernel⟩
theorem row1 : Row 1008 1081 883 0 760 1 900 1 24 :=
  (Row.extend 10 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single c0) (Row.single c1)) (Row.extend 3 (Row.single c2) (Row.extend 4 (Row.single c3) (Row.single c4)))) (Row.extend 7 (Row.extend 6 (Row.single c5) (Row.single c6)) (Row.extend 8 (Row.single c7) (Row.extend 9 (Row.single c8) (Row.single c9))))) (Row.extend 15 (Row.extend 12 (Row.extend 11 (Row.single c10) (Row.single c11)) (Row.extend 13 (Row.single c12) (Row.extend 14 (Row.single c13) (Row.single c14)))) (Row.extend 18 (Row.extend 16 (Row.single c15) (Row.extend 17 (Row.single c16) (Row.single c17))) (Row.extend 20 (Row.single c18) (Row.extend 22 (Row.single c19) (Row.single c20))))))
theorem tail75000 : depthTail 75000 24618 = 233863991549338920 := (depthTailFast_eq 75000 24618).symm.trans (by decide +kernel)
theorem drift46 : drift 75000 24618 2019925433 420070 6 901 1 12501 = 198759311970793118331181259217648 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b46 : Book := ⟨Grid.plan46,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,198759311970793118331181259217648,233863991549338920,141039955926558352043795200⟩
theorem c46 : b46.Checked := ⟨valid75000_54946,Grid.audit46.audit,drift46,tail75000,by decide +kernel⟩
theorem drift47 : drift 75000 24618 2019925433 401964 6 901 2 12501 = 188627793869504305038970904532768 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b47 : Book := ⟨Grid.plan47,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,188627793869504305038970904532768,233863991549338920,128339204934268023471595968⟩
theorem c47 : b47.Checked := ⟨valid75000_54946,Grid.audit47.audit,drift47,tail75000,by decide +kernel⟩
theorem drift48 : drift 75000 24618 2019925433 383857 6 901 3 12501 = 178495799040074123707589934863010 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b48 : Book := ⟨Grid.plan48,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,178495799040074123707589934863010,233863991549338920,116531850026240176133059914⟩
theorem c48 : b48.Checked := ⟨valid75000_54946,Grid.audit48.audit,drift48,tail75000,by decide +kernel⟩
theorem drift49 : drift 75000 24618 2019925433 380236 6 901 4 12501 = 175269688066501357801737636135960 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b49 : Book := ⟨Grid.plan49,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,175269688066501357801737636135960,233863991549338920,120253916872532724869568480⟩
theorem c49 : b49.Checked := ⟨valid75000_54946,Grid.audit49.audit,drift49,tail75000,by decide +kernel⟩
theorem drift50 : drift 75000 24618 2019925433 376615 6 901 5 12501 = 172043577092928591895885337408910 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b50 : Book := ⟨Grid.plan50,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,172043577092928591895885337408910,233863991549338920,117508158426082814969449710⟩
theorem c50 : b50.Checked := ⟨valid75000_54946,Grid.audit50.audit,drift50,tail75000,by decide +kernel⟩
theorem drift51 : drift 75000 24618 2019925433 372994 6 901 6 12501 = 168817466119355825990033038681860 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b51 : Book := ⟨Grid.plan51,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,168817466119355825990033038681860,233863991549338920,116074432266404801915323312⟩
theorem c51 : b51.Checked := ⟨valid75000_54946,Grid.audit51.audit,drift51,tail75000,by decide +kernel⟩
theorem drift52 : drift 75000 24618 2019925433 369372 6 901 7 12501 = 165590878417641692045010124969932 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b52 : Book := ⟨Grid.plan52,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,165590878417641692045010124969932,233863991549338920,116063915242972386140195628⟩
theorem c52 : b52.Checked := ⟨valid75000_54946,Grid.audit52.audit,drift52,tail75000,by decide +kernel⟩
theorem drift53 : drift 75000 24618 2019925433 367561 6 901 8 12501 = 163227645379945077037970948872062 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b53 : Book := ⟨Grid.plan53,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,163227645379945077037970948872062,233863991549338920,127177677111191050162400070⟩
theorem c53 : b53.Checked := ⟨valid75000_54946,Grid.audit53.audit,drift53,tail75000,by decide +kernel⟩
theorem drift54 : drift 75000 24618 2019925433 365751 6 901 9 12501 = 160864889070389830070102387759070 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b54 : Book := ⟨Grid.plan54,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,160864889070389830070102387759070,233863991549338920,139079098679504202752878068⟩
theorem c54 : b54.Checked := ⟨valid75000_54946,Grid.audit54.audit,drift54,tail75000,by decide +kernel⟩
theorem drift55 : drift 75000 24618 2019925433 363940 6 901 10 12501 = 158501656032693215063063211661200 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b55 : Book := ⟨Grid.plan55,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,158501656032693215063063211661200,233863991549338920,147264362551629949431924480⟩
theorem c55 : b55.Checked := ⟨valid75000_54946,Grid.audit55.audit,drift55,tail75000,by decide +kernel⟩
theorem drift56 : drift 75000 24618 2019925433 362130 6 901 11 12501 = 156138899723137968095194650548208 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b56 : Book := ⟨Grid.plan56,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,156138899723137968095194650548208,233863991549338920,155979297678789892824417840⟩
theorem c56 : b56.Checked := ⟨valid75000_54946,Grid.audit56.audit,drift56,tail75000,by decide +kernel⟩
theorem drift57 : drift 75000 24618 2019925433 340402 6 901 12 12501 = 144280672293814116927016820635212 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b57 : Book := ⟨Grid.plan57,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,144280672293814116927016820635212,233863991549338920,142204400462098167726760416⟩
theorem c57 : b57.Checked := ⟨valid75000_54946,Grid.audit57.audit,drift57,tail75000,by decide +kernel⟩
theorem drift58 : drift 75000 24618 2019925433 318674 6 901 13 12501 = 132422444864490265758838990722216 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b58 : Book := ⟨Grid.plan58,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,132422444864490265758838990722216,233863991549338920,134590086379068789807876180⟩
theorem c58 : b58.Checked := ⟨valid75000_54946,Grid.audit58.audit,drift58,tail75000,by decide +kernel⟩
theorem drift59 : drift 75000 24618 2019925433 296946 6 901 14 12501 = 120564217435166414590661160809220 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b59 : Book := ⟨Grid.plan59,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,120564217435166414590661160809220,233863991549338920,116424808974129474437957088⟩
theorem c59 : b59.Checked := ⟨valid75000_54946,Grid.audit59.audit,drift59,tail75000,by decide +kernel⟩
theorem drift60 : drift 75000 24618 2019925433 275218 6 901 15 12501 = 108705990005842563422483330896224 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b60 : Book := ⟨Grid.plan60,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,108705990005842563422483330896224,233863991549338920,106181492961000276495725792⟩
theorem c60 : b60.Checked := ⟨valid75000_54946,Grid.audit60.audit,drift60,tail75000,by decide +kernel⟩
theorem drift61 : drift 75000 24618 2019925433 294475 6 901 17 12501 = 114886587076808701592905217724246 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b61 : Book := ⟨Grid.plan61,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,114886587076808701592905217724246,233863991549338920,125332934428745538377206410⟩
theorem c61 : b61.Checked := ⟨valid75000_54946,Grid.audit61.audit,drift61,tail75000,by decide +kernel⟩
theorem drift62 : drift 75000 24618 2019925433 411380 6 901 19 12501 = 167618733696081128695539147919212 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b62 : Book := ⟨Grid.plan62,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,167618733696081128695539147919212,233863991549338920,147346699090178491533618800⟩
theorem c62 : b62.Checked := ⟨valid75000_54946,Grid.audit62.audit,drift62,tail75000,by decide +kernel⟩
theorem drift63 : drift 75000 24618 2019925433 387180 6 901 21 12501 = 153082155927616388628545636903988 := calcDrift6 axis6_75000 (by decide) (by decide) (by decide)
def b63 : Book := ⟨Grid.plan63,x75000_54946,4105,2019925433,901,3000,1008,883,0,810,153082155927616388628545636903988,233863991549338920,139580358243528191023067040⟩
theorem c63 : b63.Checked := ⟨valid75000_54946,Grid.audit63.audit,drift63,tail75000,by decide +kernel⟩
theorem row901 : Row 1008 1081 883 0 810 901 3000 1 24 :=
  (Row.extend 9 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c46) (Row.single c47)) (Row.extend 3 (Row.single c48) (Row.single c49))) (Row.extend 6 (Row.extend 5 (Row.single c50) (Row.single c51)) (Row.extend 7 (Row.single c52) (Row.extend 8 (Row.single c53) (Row.single c54))))) (Row.extend 13 (Row.extend 11 (Row.extend 10 (Row.single c55) (Row.single c56)) (Row.extend 12 (Row.single c57) (Row.single c58))) (Row.extend 16 (Row.extend 14 (Row.single c59) (Row.single c60)) (Row.extend 18 (Row.single c61) (Row.extend 20 (Row.single c62) (Row.single c63))))))
theorem tail52000 : depthTail 52000 17068 = 54041066286024870 := (depthTailFast_eq 52000 17068).symm.trans (by decide +kernel)
theorem drift80 : drift 52000 17068 1977094433 291249 6 3001 1 8667 = 31109773406558256830767609386636 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b80 : Book := ⟨Grid.plan80,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,31109773406558256830767609386636,54041066286024870,22716671963714466768741140⟩
theorem c80 : b80.Checked := ⟨valid52000_38096,Grid.audit80.audit,drift80,tail52000,by decide +kernel⟩
theorem drift81 : drift 52000 17068 1977094433 278695 6 3001 2 8667 = 29524206725124378810314630708436 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b81 : Book := ⟨Grid.plan81,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,29524206725124378810314630708436,54041066286024870,19579553508498941922591600⟩
theorem c81 : b81.Checked := ⟨valid52000_38096,Grid.audit81.audit,drift81,tail52000,by decide +kernel⟩
theorem drift82 : drift 52000 17068 1977094433 266141 6 3001 3 8667 = 27938640043690500789861652030236 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b82 : Book := ⟨Grid.plan82,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,27938640043690500789861652030236,54041066286024870,19131036376979971016522448⟩
theorem c82 : b82.Checked := ⟨valid52000_38096,Grid.audit82.audit,drift82,tail52000,by decide +kernel⟩
theorem drift83 : drift 52000 17068 1977094433 263630 6 3001 4 8667 = 27433903046307488002177304227752 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b83 : Book := ⟨Grid.plan83,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,27433903046307488002177304227752,54041066286024870,19902212893312056155466120⟩
theorem c83 : b83.Checked := ⟨valid52000_38096,Grid.audit83.audit,drift83,tail52000,by decide +kernel⟩
theorem drift84 : drift 52000 17068 1977094433 261119 6 3001 5 8667 = 26929166048924475214492956425268 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b84 : Book := ⟨Grid.plan84,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,26929166048924475214492956425268,54041066286024870,18358004642334634468820640⟩
theorem c84 : b84.Checked := ⟨valid52000_38096,Grid.audit84.audit,drift84,tail52000,by decide +kernel⟩
theorem drift85 : drift 52000 17068 1977094433 258609 6 3001 6 8667 = 26424536671743000897906165989196 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b85 : Book := ⟨Grid.plan85,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,26424536671743000897906165989196,54041066286024870,18757925082753238701564434⟩
theorem c85 : b85.Checked := ⟨valid52000_38096,Grid.audit85.audit,drift85,tail52000,by decide +kernel⟩
theorem drift86 : drift 52000 17068 1977094433 256098 6 3001 7 8667 = 25919799674359988110221818186712 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b86 : Book := ⟨Grid.plan86,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,25919799674359988110221818186712,54041066286024870,18566884519475371463714000⟩
theorem c86 : b86.Checked := ⟨valid52000_38096,Grid.audit86.audit,drift86,tail52000,by decide +kernel⟩
theorem drift87 : drift 52000 17068 1977094433 254843 6 3001 8 8667 = 25550233650109295021069522597700 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b87 : Book := ⟨Grid.plan87,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,25550233650109295021069522597700,54041066286024870,19882528937513371814330700⟩
theorem c87 : b87.Checked := ⟨valid52000_38096,Grid.audit87.audit,drift87,tail52000,by decide +kernel⟩
theorem drift88 : drift 52000 17068 1977094433 253587 6 3001 9 8667 = 25180560005657063460819669642276 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b88 : Book := ⟨Grid.plan88,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,25180560005657063460819669642276,54041066286024870,21636820701096987316646826⟩
theorem c88 : b88.Checked := ⟨valid52000_38096,Grid.audit88.audit,drift88,tail52000,by decide +kernel⟩
theorem drift89 : drift 52000 17068 1977094433 252332 6 3001 10 8667 = 24810993981406370371667374053264 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b89 : Book := ⟨Grid.plan89,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,24810993981406370371667374053264,54041066286024870,23539999672549705824031092⟩
theorem c89 : b89.Checked := ⟨valid52000_38096,Grid.audit89.audit,drift89,tail52000,by decide +kernel⟩
theorem drift90 : drift 52000 17068 1977094433 251076 6 3001 11 8667 = 24441320336954138811417521097840 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b90 : Book := ⟨Grid.plan90,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,24441320336954138811417521097840,54041066286024870,25298568487542764544511968⟩
theorem c90 : b90.Checked := ⟨valid52000_38096,Grid.audit90.audit,drift90,tail52000,by decide +kernel⟩
theorem drift91 : drift 52000 17068 1977094433 236012 6 3001 12 8667 = 22585626949658698336095552725520 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b91 : Book := ⟨Grid.plan91,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,22585626949658698336095552725520,54041066286024870,23459834531736335772600288⟩
theorem c91 : b91.Checked := ⟨valid52000_38096,Grid.audit91.audit,drift91,tail52000,by decide +kernel⟩
theorem drift92 : drift 52000 17068 1977094433 220947 6 3001 13 8667 = 20729825942161719389676026986788 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b92 : Book := ⟨Grid.plan92,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,20729825942161719389676026986788,54041066286024870,20898812878922285223177960⟩
theorem c92 : b92.Checked := ⟨valid52000_38096,Grid.audit92.audit,drift92,tail52000,by decide +kernel⟩
theorem drift93 : drift 52000 17068 1977094433 190818 6 3001 15 8667 = 17018331547369299967934532875736 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b93 : Book := ⟨Grid.plan93,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,17018331547369299967934532875736,54041066286024870,16875524080370265744622144⟩
theorem c93 : b93.Checked := ⟨valid52000_38096,Grid.audit93.audit,drift93,tail52000,by decide +kernel⟩
theorem drift94 : drift 52000 17068 1977094433 204170 6 3001 17 8667 = 17986271135671142339084887724856 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b94 : Book := ⟨Grid.plan94,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,17986271135671142339084887724856,54041066286024870,20146064028290246289355392⟩
theorem c94 : b94.Checked := ⟨valid52000_38096,Grid.audit94.audit,drift94,tail52000,by decide +kernel⟩
theorem drift95 : drift 52000 17068 1977094433 285223 6 3001 19 8667 = 26240205988329016485966506032788 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b95 : Book := ⟨Grid.plan95,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,26240205988329016485966506032788,54041066286024870,22668275335966795419640704⟩
theorem c95 : b95.Checked := ⟨valid52000_38096,Grid.audit95.audit,drift95,tail52000,by decide +kernel⟩
theorem drift96 : drift 52000 17068 1977094433 268445 6 3001 21 8667 = 23965548904276724687713410888348 := calcDrift6 axis6_52000 (by decide) (by decide) (by decide)
def b96 : Book := ⟨Grid.plan96,x52000_38096,2845,1977094433,3001,6000,1008,883,0,860,23965548904276724687713410888348,54041066286024870,19869998778989706145951505⟩
theorem c96 : b96.Checked := ⟨valid52000_38096,Grid.audit96.audit,drift96,tail52000,by decide +kernel⟩
theorem row3001 : Row 1008 1081 883 0 860 3001 6000 1 24 :=
  (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c80) (Row.single c81)) (Row.extend 3 (Row.single c82) (Row.single c83))) (Row.extend 6 (Row.extend 5 (Row.single c84) (Row.single c85)) (Row.extend 7 (Row.single c86) (Row.single c87)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c88) (Row.single c89)) (Row.extend 11 (Row.single c90) (Row.single c91))) (Row.extend 16 (Row.extend 14 (Row.single c92) (Row.single c93)) (Row.extend 18 (Row.single c94) (Row.extend 20 (Row.single c95) (Row.single c96))))))
theorem tail37000 : depthTail 37000 12145 = 13854749722921008 := (depthTailFast_eq 37000 12145).symm.trans (by decide +kernel)
theorem drift110 : drift 37000 12145 1930319433 207234 6 6001 1 6167 = 5532068567505484179596606274456 := calcDrift6 axis6_37000 (by decide) (by decide) (by decide)
def b110 : Book := ⟨Grid.plan110,x37000_27107,2025,1930319433,6001,11000,1008,883,0,930,5532068567505484179596606274456,13854749722921008,3961653473546172645107176⟩
theorem c110 : b110.Checked := ⟨valid37000_27107,Grid.audit110.audit,drift110,tail37000,by decide +kernel⟩
theorem drift111 : drift 37000 12145 1930319433 189370 6 6001 3 6167 = 4968269863208238076348453374624 := calcDrift6 axis6_37000 (by decide) (by decide) (by decide)
def b111 : Book := ⟨Grid.plan111,x37000_27107,2025,1930319433,6001,11000,1008,883,0,930,4968269863208238076348453374624,13854749722921008,3511252726768956926088264⟩
theorem c111 : b111.Checked := ⟨valid37000_27107,Grid.audit111.audit,drift111,tail37000,by decide +kernel⟩
theorem drift112 : drift 37000 12145 1930319433 185796 6 6001 5 6167 = 4788812829533833642623461175972 := calcDrift6 axis6_37000 (by decide) (by decide) (by decide)
def b112 : Book := ⟨Grid.plan112,x37000_27107,2025,1930319433,6001,11000,1008,883,0,930,4788812829533833642623461175972,13854749722921008,3306790189982049118241012⟩
theorem c112 : b112.Checked := ⟨valid37000_27107,Grid.audit112.audit,drift112,tail37000,by decide +kernel⟩
theorem drift113 : drift 37000 12145 1930319433 182224 6 6001 7 6167 = 4609409587555807493246897691204 := calcDrift6 axis6_37000 (by decide) (by decide) (by decide)
def b113 : Book := ⟨Grid.plan113,x37000_27107,2025,1930319433,6001,11000,1008,883,0,930,4609409587555807493246897691204,13854749722921008,3240099533341015457483928⟩
theorem c113 : b113.Checked := ⟨valid37000_27107,Grid.audit113.audit,drift113,tail37000,by decide +kernel⟩
theorem drift114 : drift 37000 12145 1930319433 180437 6 6001 9 6167 = 4478015434595400124842961347906 := calcDrift6 axis6_37000 (by decide) (by decide) (by decide)
def b114 : Book := ⟨Grid.plan114,x37000_27107,2025,1930319433,6001,11000,1008,883,0,930,4478015434595400124842961347906,13854749722921008,3888921695412935296028774⟩
theorem c114 : b114.Checked := ⟨valid37000_27107,Grid.audit114.audit,drift114,tail37000,by decide +kernel⟩
theorem drift115 : drift 37000 12145 1930319433 178650 6 6001 11 6167 = 4346621281634992756439025004608 := calcDrift6 axis6_37000 (by decide) (by decide) (by decide)
def b115 : Book := ⟨Grid.plan115,x37000_27107,2025,1930319433,6001,11000,1008,883,0,930,4346621281634992756439025004608,13854749722921008,4547302558339624087940518⟩
theorem c115 : b115.Checked := ⟨valid37000_27107,Grid.audit115.audit,drift115,tail37000,by decide +kernel⟩
theorem drift116 : drift 37000 12145 1930319433 157213 6 6001 13 6167 = 3686723711757941664722974751010 := calcDrift6 axis6_37000 (by decide) (by decide) (by decide)
def b116 : Book := ⟨Grid.plan116,x37000_27107,2025,1930319433,6001,11000,1008,883,0,930,3686723711757941664722974751010,13854749722921008,3902121116318559980315268⟩
theorem c116 : b116.Checked := ⟨valid37000_27107,Grid.audit116.audit,drift116,tail37000,by decide +kernel⟩
theorem drift117 : drift 37000 12145 1930319433 198240 6 6001 17 6167 = 4623517130921057040049636034556 := calcDrift6 axis6_37000 (by decide) (by decide) (by decide)
def b117 : Book := ⟨Grid.plan117,x37000_27107,2025,1930319433,6001,11000,1008,883,0,930,4623517130921057040049636034556,13854749722921008,5594372022249166088827336⟩
theorem c117 : b117.Checked := ⟨valid37000_27107,Grid.audit117.audit,drift117,tail37000,by decide +kernel⟩
theorem drift118 : drift 37000 12145 1930319433 191008 6 6001 21 6167 = 4262343812324360229965645654124 := calcDrift6 axis6_37000 (by decide) (by decide) (by decide)
def b118 : Book := ⟨Grid.plan118,x37000_27107,2025,1930319433,6001,11000,1008,883,0,930,4262343812324360229965645654124,13854749722921008,3736841174194633462386496⟩
theorem c118 : b118.Checked := ⟨valid37000_27107,Grid.audit118.audit,drift118,tail37000,by decide +kernel⟩
theorem row6001 : Row 1008 1081 883 0 930 6001 11000 1 24 :=
  (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single c110) (Row.single c111)) (Row.extend 6 (Row.single c112) (Row.single c113))) (Row.extend 12 (Row.extend 10 (Row.single c114) (Row.single c115)) (Row.extend 16 (Row.single c116) (Row.extend 20 (Row.single c117) (Row.single c118)))))
theorem schedule : Lane 1008 1081 883 0 := ⟨row1,row901,row3001,row6001⟩
end Iris71.Geo.Radial.Sextic.Catalog
