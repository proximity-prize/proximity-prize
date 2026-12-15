import ProximityPrize.SubmissionLower.Solve12Pack

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

namespace Koala6979.Solve12

open K1_13 (Shape)
open Proof07 (Packing PairCheck dot)
open Packs

/-! Packing certificates for the larger roots from reduced contact orders. -/

def full132Vector : Shape := ⟨695901692145312460800,3675711023748800870400,90994068919631462400⟩

private def full132Root : Shape := ⟨132,57,17⟩

private def full132LeftRate : Shape := ⟨6446967820480750934,71672140641515904000,223237319322842265600⟩

private theorem full132LeftFront : Front full132Root full132Vector full132LeftRate 90 2 55 :=
  (Front.join 29
    (Front.join 8
      (front (by unfold Three; decide +kernel))
      (Front.join 17
        (front (by unfold Three; decide +kernel))
        (front (by unfold Three; decide +kernel))))
    (Front.join 41
      (front (by unfold Three; decide +kernel))
      (Front.join 50
        (front (by unfold Three; decide +kernel))
        (front (by unfold Three; decide +kernel)))))

private theorem full132LeftBack : Back full132Root full132LeftRate 131 2 28 :=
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
        (Back.join 26
          (back (by unfold Three; decide +kernel))
          (back (by unfold Three; decide +kernel))))))

private def full132RightRate : Shape := ⟨6446967820480750934,28396291224184968534,85638043310238156800⟩

private theorem full132RightFront : Front full132Root full132Vector full132RightRate 131 2 55 :=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 50
      (front (by unfold Three; decide +kernel))
      (front (by unfold Three; decide +kernel))))

private theorem full132RightBack : Back full132Root full132RightRate 41 2 28 :=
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
        (Back.join 26
          (back (by unfold Three; decide +kernel))
          (back (by unfold Three; decide +kernel))))))

private theorem full132Check {a : Shape} (ha : Ray a) :
    PairCheck full132Root full132Vector a := by
  intro x hx
  constructor
  · have h : Three (fun z => bound full132Root 132 57 z ≤ dot full132Vector z) := by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (h.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 57 at hj
  have hxb := hx.2.1
  have hxj := hx.2.2.1
  have hyb := hy.2.1
  have hyj := hy.2.2.1
  by_cases h : x.b ≤ 90
  · exact pair full132LeftFront full132LeftBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair full132RightFront full132RightBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem full132Pack : Packing ⟨132,57,17⟩ full132Vector :=
  ⟨full132Check (Or.inl rfl), full132Check (Or.inr (Or.inl rfl)),
    full132Check (Or.inr (Or.inr rfl))⟩

def full135Vector : Shape := ⟨722190554768511590400,3843896325822014515200,47225989108546560000⟩

private def full135Root : Shape := ⟨135,58,18⟩

private def full135LeftRate : Shape := ⟨6446967820480750934,73289989044259430400,228251412930617164800⟩

private theorem full135LeftFront : Front full135Root full135Vector full135LeftRate 90 2 56 :=
  (Front.join 29
    (Front.join 8
      (front (by unfold Three; decide +kernel))
      (Front.join 17
        (front (by unfold Three; decide +kernel))
        (front (by unfold Three; decide +kernel))))
    (Front.join 44
      (front (by unfold Three; decide +kernel))
      (Front.join 53
        (front (by unfold Three; decide +kernel))
        (front (by unfold Three; decide +kernel)))))

private theorem full135LeftBack : Back full135Root full135LeftRate 134 2 29 :=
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
        (Back.join 26
          (back (by unfold Three; decide +kernel))
          (back (by unfold Three; decide +kernel))))))

private def full135RightRate : Shape := ⟨6446967820480750934,29821563825300053334,89935816467119513600⟩

private theorem full135RightFront : Front full135Root full135Vector full135RightRate 134 2 56 :=
  (Front.join 50
    (Front.join 38
      (front (by unfold Three; decide +kernel))
      (front (by unfold Three; decide +kernel)))
    (Front.join 53
      (front (by unfold Three; decide +kernel))
      (front (by unfold Three; decide +kernel))))

private theorem full135RightBack : Back full135Root full135RightRate 44 2 29 :=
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
        (Back.join 26
          (back (by unfold Three; decide +kernel))
          (back (by unfold Three; decide +kernel))))))

private theorem full135Check {a : Shape} (ha : Ray a) :
    PairCheck full135Root full135Vector a := by
  intro x hx
  constructor
  · have h : Three (fun z => bound full135Root 135 58 z ≤ dot full135Vector z) := by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (h.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 58 at hj
  have hxb := hx.2.1
  have hxj := hx.2.2.1
  have hyb := hy.2.1
  have hyj := hy.2.2.1
  by_cases h : x.b ≤ 90
  · exact pair full135LeftFront full135LeftBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair full135RightFront full135RightBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem full135Pack : Packing ⟨135,58,18⟩ full135Vector :=
  ⟨full135Check (Or.inl rfl), full135Check (Or.inr (Or.inl rfl)),
    full135Check (Or.inr (Or.inr rfl))⟩

theorem original_vector_fails_at_130 :
    ¬ Packing ⟨130,56,17⟩ Proof07.Retained.vFull := by
  intro h
  have hx : Proof07.Eligible ⟨130,56,17⟩ ⟨130,56,17⟩ := by
    unfold Proof07.Eligible K1_13.InBox
    decide +kernel
  have hh := (h.second _ hx).1
  unfold Proof07.item at hh
  rw [Proof08.naturalCost_eq] at hh
  exact (show ¬ (Proof08.naturalCost (Proof07.coverChart ⟨130,56,17⟩ ⟨130,56,17⟩)
      ⟨1,1,0⟩ Part41.bank ≤ dot Proof07.Retained.vFull ⟨1,1,0⟩) by decide +kernel) hh

theorem full132Price :
    dot full132Vector Part41.bank / (1920*315*487) = 251034809300100784 := by decide

theorem full135Price :
    dot full135Vector Part41.bank / (1920*325*476) ≤ 259620020465988654 := by decide

end Koala6979.Solve12
