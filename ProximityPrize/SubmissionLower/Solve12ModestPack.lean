import ProximityPrize.SubmissionLower.Solve12Pack

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

namespace Koala6979.Solve12

open K1_13 (Shape)
open Proof07 (Packing PairCheck dot)
open Packs
def modest131Vector : Shape := ⟨596723600080359014400,3481068098388762316800,69431124889255680000⟩

private def modest131Root : Shape := ⟨136,53,16⟩

private def modest131Tile0x0Rate : Shape := ⟨5730710763630451200,73829271845173939200,229922777466542131200⟩
private theorem modest131Tile0x0Front : Front modest131Root modest131Vector modest131Tile0x0Rate 127 2 51 :=
  (Front.join 26
    (Front.join 11
      (Front.join 5
        (front (by unfold Three; decide +kernel))
        (Front.join 8
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel))))
      (Front.join 17
        (Front.join 14
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel)))
        (Front.join 23
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel)))))
    (Front.join 38
      (Front.join 32
        (Front.join 29
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel)))
        (Front.join 35
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel))))
      (Front.join 44
        (Front.join 41
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel)))
        (Front.join 47
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel))))))
private theorem modest131Tile0x0Back : Back modest131Root modest131Tile0x0Rate 135 2 26 :=
  (Back.join 14
    (Back.join 8
      (Back.join 5
        (back (by unfold Three; decide +kernel))
        (back (by unfold Three; decide +kernel)))
      (Back.join 11
        (back (by unfold Three; decide +kernel))
        (back (by unfold Three; decide +kernel))))
    (Back.join 20
      (Back.join 17
        (back (by unfold Three; decide +kernel))
        (back (by unfold Three; decide +kernel)))
      (Back.join 23
        (back (by unfold Three; decide +kernel))
        (back (by unfold Three; decide +kernel)))))
private def modest131Tile1x0Rate : Shape := ⟨5730710763630451200,20821806891500870400,62866448591021644800⟩
private theorem modest131Tile1x0Front : Front modest131Root modest131Vector modest131Tile1x0Rate 135 2 51 :=
  (Front.join 35
    (front (by unfold Three; decide +kernel))
    (Front.join 47
      (front (by unfold Three; decide +kernel))
      (front (by unfold Three; decide +kernel))))
private theorem modest131Tile1x0Back : Back modest131Root modest131Tile1x0Rate 8 2 26 :=
  (Back.join 14
    (Back.join 8
      (back (by unfold Three; decide +kernel))
      (back (by unfold Three; decide +kernel)))
    (Back.join 20
      (back (by unfold Three; decide +kernel))
      (Back.join 23
        (back (by unfold Three; decide +kernel))
        (back (by unfold Three; decide +kernel)))))
private theorem modest131Check {a : Shape} (ha : Ray a) :
    PairCheck modest131Root modest131Vector a := by
  intro x hx
  constructor
  · have h : Three (fun z => bound modest131Root 136 53 z ≤ dot modest131Vector z) := by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (h.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 53 at hj
  have hxb := hx.2.1
  have hxj := hx.2.2.1
  have hyb := hy.2.1
  have hyj := hy.2.2.1
  by_cases hb0 : x.b ≤ 127
  ·
    exact pair modest131Tile0x0Front modest131Tile0x0Back hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  ·
    exact pair modest131Tile1x0Front modest131Tile1x0Back hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
theorem modest131Pack : Packing ⟨136,53,16⟩ modest131Vector :=
  ⟨modest131Check (Or.inl rfl), modest131Check (Or.inr (Or.inl rfl)),
    modest131Check (Or.inr (Or.inr rfl))⟩

def modest361Vector : Shape := ⟨485467304738257612800,3030555392895300710400,28923425672566118400⟩

private def modest361Root : Shape := ⟨132,47,16⟩

private def modest361Tile0x0Rate : Shape := ⟨5014464603497472000,71672140641515904000,223237319322842265600⟩
private theorem modest361Tile0x0Front : Front modest361Root modest361Vector modest361Tile0x0Rate 125 2 44 :=
  (Front.join 23
    (Front.join 11
      (Front.join 5
        (front (by unfold Three; decide +kernel))
        (Front.join 8
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel))))
      (Front.join 17
        (Front.join 14
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel)))
        (Front.join 20
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel)))))
    (Front.join 32
      (Front.join 26
        (front (by unfold Three; decide +kernel))
        (Front.join 29
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel))))
      (Front.join 38
        (Front.join 35
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel)))
        (Front.join 41
          (front (by unfold Three; decide +kernel))
          (front (by unfold Three; decide +kernel))))))
private theorem modest361Tile0x0Back : Back modest361Root modest361Tile0x0Rate 131 2 23 :=
  (Back.join 11
    (Back.join 5
      (back (by unfold Three; decide +kernel))
      (Back.join 8
        (back (by unfold Three; decide +kernel))
        (back (by unfold Three; decide +kernel))))
    (Back.join 17
      (Back.join 14
        (back (by unfold Three; decide +kernel))
        (back (by unfold Three; decide +kernel)))
      (Back.join 20
        (back (by unfold Three; decide +kernel))
        (back (by unfold Three; decide +kernel)))))
private def modest361Tile0x1Rate : Shape := ⟨979771007352268800,71672140641515904000,223237319322842265600⟩
private theorem modest361Tile0x1Front : Front modest361Root modest361Vector modest361Tile0x1Rate 125 45 45 :=
  (front (by unfold Three; decide +kernel))
private theorem modest361Tile0x1Back : Back modest361Root modest361Tile0x1Rate 131 2 2 :=
  (back (by unfold Three; decide +kernel))
private def modest361Tile1x0Rate : Shape := ⟨5014464603497472000,18317885868161609143,55393156348904206629⟩
private theorem modest361Tile1x0Front : Front modest361Root modest361Vector modest361Tile1x0Rate 131 2 44 :=
  (Front.join 32
    (front (by unfold Three; decide +kernel))
    (Front.join 41
      (front (by unfold Three; decide +kernel))
      (front (by unfold Three; decide +kernel))))
private theorem modest361Tile1x0Back : Back modest361Root modest361Tile1x0Rate 6 2 23 :=
  (Back.join 14
    (Back.join 8
      (back (by unfold Three; decide +kernel))
      (back (by unfold Three; decide +kernel)))
    (Back.join 17
      (back (by unfold Three; decide +kernel))
      (Back.join 20
        (back (by unfold Three; decide +kernel))
        (back (by unfold Three; decide +kernel)))))
private def modest361Tile1x1Rate : Shape := ⟨979771007352268800,4261790527202304000,14316752332221465600⟩
private theorem modest361Tile1x1Front : Front modest361Root modest361Vector modest361Tile1x1Rate 131 45 45 :=
  (front (by unfold Three; decide +kernel))
private theorem modest361Tile1x1Back : Back modest361Root modest361Tile1x1Rate 6 2 2 :=
  (back (by unfold Three; decide +kernel))
private theorem modest361Check {a : Shape} (ha : Ray a) :
    PairCheck modest361Root modest361Vector a := by
  intro x hx
  constructor
  · have h : Three (fun z => bound modest361Root 132 47 z ≤ dot modest361Vector z) := by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (h.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 47 at hj
  have hxb := hx.2.1
  have hxj := hx.2.2.1
  have hyb := hy.2.1
  have hyj := hy.2.2.1
  by_cases hb0 : x.b ≤ 125
  ·
    by_cases hj0 : x.j ≤ 44
    · exact pair modest361Tile0x0Front modest361Tile0x0Back hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    ·
      exact pair modest361Tile0x1Front modest361Tile0x1Back hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  ·
    by_cases hj0 : x.j ≤ 44
    · exact pair modest361Tile1x0Front modest361Tile1x0Back hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    ·
      exact pair modest361Tile1x1Front modest361Tile1x1Back hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
theorem modest361Pack : Packing ⟨132,47,16⟩ modest361Vector :=
  ⟨modest361Check (Or.inl rfl), modest361Check (Or.inr (Or.inl rfl)),
    modest361Check (Or.inr (Or.inr rfl))⟩

end Koala6979.Solve12
