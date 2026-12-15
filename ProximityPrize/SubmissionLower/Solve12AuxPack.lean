import ProximityPrize.SubmissionLower.Solve12Pack

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

namespace Koala6979.Solve12

open K1_13 (Shape)
open Proof07 (Packing PairCheck dot)
open Packs

/-! Packing certificates for the larger roots from reduced contact orders. -/

def aux7648Vector : Shape := ⟨483161965535791411200,1817290990673635276800,64812270653615923200⟩

private def aux7648Root : Shape := ⟨76,48,14⟩

private def aux7648LeftLowRate : Shape := ⟨5730710763630451200,43459902910867507200,131173188590157523200⟩

private theorem aux7648LeftLowFront : Front aux7648Root aux7648Vector aux7648LeftLowRate 53 2 42 :=
  (Front.join 23
    (Front.join 11
      (front (by unfold Three; decide +kernel))
      (front (by unfold Three; decide +kernel)))
    (Front.join 35
      (front (by unfold Three; decide +kernel))
      (Front.join 41
        (front (by unfold Three; decide +kernel))
        (front (by unfold Three; decide +kernel)))))

private theorem aux7648LeftLowBack : Back aux7648Root aux7648LeftLowRate 75 2 24 :=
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

private def aux7648LeftHighRate : Shape := ⟨979771007352268800,41472303790303411200,129640905311044147200⟩

private theorem aux7648LeftHighFront : Front aux7648Root aux7648Vector aux7648LeftHighRate 53 43 46 :=
  (front (by unfold Three; decide +kernel))

private theorem aux7648LeftHighBack : Back aux7648Root aux7648LeftHighRate 75 2 5 :=
  (back (by unfold Three; decide +kernel))

private def aux7648RightLowRate : Shape := ⟨5730710763630451200,20821806891500870400,62866448591021644800⟩

private theorem aux7648RightLowFront : Front aux7648Root aux7648Vector aux7648RightLowRate 75 2 42 :=
  (Front.join 29
    (front (by unfold Three; decide +kernel))
    (Front.join 41
      (front (by unfold Three; decide +kernel))
      (front (by unfold Three; decide +kernel))))

private theorem aux7648RightLowBack : Back aux7648Root aux7648RightLowRate 22 2 24 :=
  (Back.join 17
    (Back.join 5
      (back (by unfold Three; decide +kernel))
      (Back.join 11
        (back (by unfold Three; decide +kernel))
        (back (by unfold Three; decide +kernel))))
    (Back.join 20
      (back (by unfold Three; decide +kernel))
      (Back.join 23
        (back (by unfold Three; decide +kernel))
        (back (by unfold Three; decide +kernel)))))

private def aux7648RightHighRate : Shape := ⟨979771007352268800,12890315341834444800,41058584907020928000⟩

private theorem aux7648RightHighFront : Front aux7648Root aux7648Vector aux7648RightHighRate 75 43 46 :=
  (front (by unfold Three; decide +kernel))

private theorem aux7648RightHighBack : Back aux7648Root aux7648RightHighRate 22 2 5 :=
  (back (by unfold Three; decide +kernel))

private theorem aux7648Check {a : Shape} (ha : Ray a) :
    PairCheck aux7648Root aux7648Vector a := by
  intro x hx
  constructor
  · have h : Three (fun z => bound aux7648Root 76 48 z ≤ dot aux7648Vector z) := by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (h.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 76 at hb
  change x.j + y.j ≤ 48 at hj
  have hxb := hx.2.1
  have hxj := hx.2.2.1
  have hyb := hy.2.1
  have hyj := hy.2.2.1
  by_cases h : x.b ≤ 53
  · by_cases h' : x.j ≤ 42
    · exact pair aux7648LeftLowFront aux7648LeftLowBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair aux7648LeftHighFront aux7648LeftHighBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases h' : x.j ≤ 42
    · exact pair aux7648RightLowFront aux7648RightLowBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair aux7648RightHighFront aux7648RightHighBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem aux7648Pack : Packing ⟨76,48,14⟩ aux7648Vector :=
  ⟨aux7648Check (Or.inl rfl), aux7648Check (Or.inr (Or.inl rfl)),
    aux7648Check (Or.inr (Or.inr rfl))⟩

def aux9642Vector : Shape := ⟨362824336990271692800,1914328502578460160000,75680186914980864000⟩

private def aux9642Root : Shape := ⟨96,42,12⟩

private def aux9642LeftLowRate : Shape := ⟨5014464603497472000,52257959808593587200,163068196029543475200⟩

private theorem aux9642LeftLowFront : Front aux9642Root aux9642Vector aux9642LeftLowRate 67 2 36 :=
  (Front.join 17
    (Front.join 5
      (front (by unfold Three; decide +kernel))
      (Front.join 11
        (front (by unfold Three; decide +kernel))
        (front (by unfold Three; decide +kernel))))
    (Front.join 26
      (front (by unfold Three; decide +kernel))
      (Front.join 35
        (front (by unfold Three; decide +kernel))
        (front (by unfold Three; decide +kernel)))))

private theorem aux9642LeftLowBack : Back aux9642Root aux9642LeftLowRate 95 2 21 :=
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

private def aux9642LeftHighRate : Shape := ⟨979771007352268800,52257959808593587200,163068196029543475200⟩

private theorem aux9642LeftHighFront : Front aux9642Root aux9642Vector aux9642LeftHighRate 67 37 40 :=
  (front (by unfold Three; decide +kernel))

private theorem aux9642LeftHighBack : Back aux9642Root aux9642LeftHighRate 95 2 5 :=
  (back (by unfold Three; decide +kernel))

private def aux9642RightLowRate : Shape := ⟨5014464603497472000,20064909743074274743,60668729239573950172⟩

private theorem aux9642RightLowFront : Front aux9642Root aux9642Vector aux9642RightLowRate 95 2 36 :=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 35
      (front (by unfold Three; decide +kernel))
      (front (by unfold Three; decide +kernel))))

private theorem aux9642RightLowBack : Back aux9642Root aux9642RightLowRate 28 2 21 :=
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

private def aux9642RightHighRate : Shape := ⟨979771007352268800,16126012147321497600,51086772122570726400⟩

private theorem aux9642RightHighFront : Front aux9642Root aux9642Vector aux9642RightHighRate 95 37 40 :=
  (front (by unfold Three; decide +kernel))

private theorem aux9642RightHighBack : Back aux9642Root aux9642RightHighRate 28 2 5 :=
  (back (by unfold Three; decide +kernel))

private theorem aux9642Check {a : Shape} (ha : Ray a) :
    PairCheck aux9642Root aux9642Vector a := by
  intro x hx
  constructor
  · have h : Three (fun z => bound aux9642Root 96 42 z ≤ dot aux9642Vector z) := by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (h.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 96 at hb
  change x.j + y.j ≤ 42 at hj
  have hxb := hx.2.1
  have hxj := hx.2.2.1
  have hyb := hy.2.1
  have hyj := hy.2.2.1
  by_cases h : x.b ≤ 67
  · by_cases h' : x.j ≤ 36
    · exact pair aux9642LeftLowFront aux9642LeftLowBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair aux9642LeftHighFront aux9642LeftHighBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases h' : x.j ≤ 36
    · exact pair aux9642RightLowFront aux9642RightLowBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair aux9642RightHighFront aux9642RightHighBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem aux9642Pack : Packing ⟨96,42,12⟩ aux9642Vector :=
  ⟨aux9642Check (Or.inl rfl), aux9642Check (Or.inr (Or.inl rfl)),
    aux9642Check (Or.inr (Or.inr rfl))⟩

def full134Vector : Shape := ⟨722190554768511590400,3817730961877671936000,46929591589430476800⟩

private def full134Root : Shape := ⟨134,58,18⟩

private def full134LeftRate : Shape := ⟨6446967820480750934,72750706243344921600,226580048394692198400⟩

private theorem full134LeftFront : Front full134Root full134Vector full134LeftRate 90 2 56 :=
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

private theorem full134LeftBack : Back full134Root full134LeftRate 133 2 29 :=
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

private def full134RightRate : Shape := ⟨6446967820480750934,29346472958261691734,88503225414825728000⟩

private theorem full134RightFront : Front full134Root full134Vector full134RightRate 133 2 56 :=
  (Front.join 50
    (Front.join 38
      (front (by unfold Three; decide +kernel))
      (front (by unfold Three; decide +kernel)))
    (Front.join 53
      (front (by unfold Three; decide +kernel))
      (front (by unfold Three; decide +kernel))))

private theorem full134RightBack : Back full134Root full134RightRate 43 2 29 :=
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

private theorem full134Check {a : Shape} (ha : Ray a) :
    PairCheck full134Root full134Vector a := by
  intro x hx
  constructor
  · have h : Three (fun z => bound full134Root 134 58 z ≤ dot full134Vector z) := by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (h.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 58 at hj
  have hxb := hx.2.1
  have hxj := hx.2.2.1
  have hyb := hy.2.1
  have hyj := hy.2.2.1
  by_cases h : x.b ≤ 90
  · exact pair full134LeftFront full134LeftBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair full134RightFront full134RightBack hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem full134Pack : Packing ⟨134,58,18⟩ full134Vector :=
  ⟨full134Check (Or.inl rfl), full134Check (Or.inr (Or.inl rfl)),
    full134Check (Or.inr (Or.inr rfl))⟩

end Koala6979.Solve12
