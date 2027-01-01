-- Adapted from Mahmoud514, PR 1028, for the existing 71.19 shared volume moments.
import ProximityPrize.SubmissionLower.TiltCost7113
/- Share exact numeric rectangle moments between the existing TowerReserve and
TrialChoice certificates, which differ only in their scalar d. The radix
separation argument follows Harry0597's FoldMom18. No mathematical claim or
benchmark change. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 44000
noncomputable section
namespace Aster71.Bevel.Tilt.SharedMoments
open Finset
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
def rdx : Nat := 0x100000000000000000000000000000000
def atomN {α : Sort _} (x : Nat) (f : Nat → α) : α := Nat.casesOn (Nat.add x 1) (f 0) f
def multiplicityN (z h s : Nat) : Nat :=
 let l := Nat.min z (Nat.min h (s /ₙ 2))
 let r := Nat.min (l +ₙ 1) (s +ₙ 1 -ₙ h)
 (2 *ₙ (h +ₙ 1) *ₙ r +ₙ r *ₙ (r -ₙ 1) +ₙ 2 *ₙ (s +ₙ 1) *ₙ (l +ₙ 1 -ₙ r) -ₙ 2 *ₙ l *ₙ (l +ₙ 1)) /ₙ 2
def packedMass (a w z p R L g : Nat) : Nat :=
 atomN g fun g =>
 let m := multiplicityN z (Nat.min g p) (Nat.min R (w -ₙ g))
 let e := Nat.min (a -ₙ g) (L -ₙ 2 *ₙ g)
 m *ₙ ((e +ₙ 1) *ₙ (rdx +ₙ g) +ₙ (e +ₙ 1) *ₙ e /ₙ 2)
def tallyN (f : Nat → Nat) (s : Nat) : Nat → Nat
| 0 => 0
| k+1 => tallyN f s k +ₙ f (s +ₙ k)
def rectangleN (f : Nat → Nat) (w c : Nat) :=
 tallyN (fun i => tallyN f (i *ₙ c) c) 0 (w /ₙ c) +ₙ tallyN f (w /ₙ c *ₙ c) (w %ₙ c)


def sAt (a w z p R L g : Nat) : Nat :=
 multiplicity z (min g p) (min R (w-g)) * (last0 a L g+1)
def tAt (a w z p R L g : Nat) : Nat :=
 let e := last0 a L g
 multiplicity z (min g p) (min R (w-g)) * ((e+1)*g + (e+1)*e/2)
def sSum (a w z p R L : Nat) : Nat := ∑ g ∈ range (w+1), sAt a w z p R L g
def tSum (a w z p R L : Nat) : Nat := ∑ g ∈ range (w+1), tAt a w z p R L g

theorem atomN_eq {α : Sort _} (x : Nat) (f : Nat → α) : atomN x f = f x := rfl
theorem multiplicityN_eq (z h s : Nat) : multiplicityN z h s = multiplicity z h s := rfl

theorem tallyN_eq (f : Nat → Nat) (s k : Nat) : tallyN f s k = tally f s k := by
 induction k with
 | zero => rfl
 | succ k ih => rw [tallyN, tally, ih] <;> rfl

theorem rectangleN_eq (f : Nat → Nat) (w c : Nat) : rectangleN f w c = rectangle f w c := by
 simp only [rectangleN, rectangle, tallyN_eq] <;> rfl

theorem packedMass_eq (a w z p R L g : Nat) :
 packedMass a w z p R L g = rdx * sAt a w z p R L g + tAt a w z p R L g := by
 unfold packedMass sAt tAt
 rw [atomN_eq, multiplicityN_eq]
 change multiplicity z (min g p) (min R (w-g)) *
   ((last0 a L g+1)*(rdx+g)+(last0 a L g+1)*last0 a L g/2) = _
 ring

theorem last_bound {a L g : Nat} (h : g ≤ a) : last0 a L g + g ≤ a := by
 have hl : last0 a L g ≤ a-g := min_le_left ..
 omega

theorem tAt_le {a w z p R L g : Nat} (h : g ≤ a) :
 tAt a w z p R L g ≤ a * sAt a w z p R L g := by
 let e := last0 a L g
 let q := multiplicity z (min g p) (min R (w-g))
 have he : e+g ≤ a := last_bound h
 have hf : (e+1)*e/2 ≤ (e+1)*e := Nat.div_le_self _ _
 change q*((e+1)*g+(e+1)*e/2) ≤ a*(q*(e+1))
 calc
  _ ≤ q*((e+1)*g+(e+1)*e) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hf _)
  _ = q*((e+1)*(e+g)) := by ring
  _ ≤ q*((e+1)*a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
  _ = _ := by ring

theorem massAt_balance {a w z p R L d n g : Nat} (ha : g ≤ a) (hn : d*a ≤ n) :
 massAt a w z p R L d n g + d*tAt a w z p R L g = n*sAt a w z p R L g := by
 let e := last0 a L g
 let q := multiplicity z (min g p) (min R (w-g))
 have he : e+g ≤ a := last_bound ha
 have hb : d*(e+g) ≤ n := (Nat.mul_le_mul_left d he).trans hn
 rw [Nat.mul_add] at hb
 have hg : d*g ≤ n := by omega
 have hd : d*e ≤ n-d*g := by omega
 have hf : (e+1)*e/2 ≤ (e+1)*e := Nat.div_le_self _ _
 have ht : d*((e+1)*e/2) ≤ (e+1)*(n-d*g) := by
  calc
   _ ≤ d*((e+1)*e) := Nat.mul_le_mul_left _ hf
   _ = (e+1)*(d*e) := by ring
   _ ≤ _ := Nat.mul_le_mul_left _ hd
 have hw : weight n d g e + d*((e+1)*e/2) = (e+1)*(n-d*g) := by
  unfold weight
  exact Nat.sub_add_cancel ht
 have hs : n-d*g+d*g=n := Nat.sub_add_cancel hg
 change q*weight n d g e + d*(q*((e+1)*g+(e+1)*e/2)) = n*(q*(e+1))
 calc
  _ = q*((weight n d g e+d*((e+1)*e/2))+(e+1)*(d*g)) := by ring
  _ = q*((e+1)*(n-d*g)+(e+1)*(d*g)) := by rw [hw]
  _ = _ := by rw [←Nat.mul_add, hs]; ring

-- Generic no-carry argument, as in the existing FoldMom18.sep certificate.
theorem sep {r s t u v z : Nat} (he : r*u+v=r*s+t) (hv : v≤z*u) (ht : t<r) (hc : z*s<r) :
 u=s ∧ v=t := by
 have hu:u≤s:=by
  by_contra! h
  have h':=Nat.mul_le_mul_left r h
  rw[Nat.mul_succ] at h'
  omega
 have hl:s≤u:=by
  by_contra! h
  have h':=Nat.mul_le_mul_left r h
  rw[Nat.mul_succ] at h'
  have hh:=Nat.mul_le_mul_left z hu
  omega
 have e:=le_antisymm hu hl
 exact ⟨e,Nat.add_left_cancel (e ▸ he: r*s+v=r*s+t)⟩

theorem verify {a w z p R L S T : Nat} (ha : w≤a)
 (hp : rectangleN (packedMass a w z p R L) (w+1) 256 = rdx*S+T)
 (ht : T<rdx) (hc : a*S<rdx) :
 sSum a w z p R L=S ∧ tSum a w z p R L=T := by
 rw [rectangleN_eq, rectangle_eq] at hp
 simp only [packedMass_eq, sum_add_distrib, ←Finset.mul_sum] at hp
 have hv : tSum a w z p R L ≤ a*sSum a w z p R L := by
  unfold tSum sSum
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro g hg
  exact tAt_le (Nat.le_trans (Nat.le_of_lt_succ (mem_range.mp hg)) ha)
 exact sep hp hv ht hc

theorem volume_eq {a w z p R L d n S T : Nat} (ha:w≤a) (hl:2*w≤L) (hn:d*a≤n)
 (h : sSum a w z p R L=S ∧ tSum a w z p R L=T) :
 volume a w z p R L d n = n*S-d*T := by
 have hb : volume a w z p R L d n + d*tSum a w z p R L = n*sSum a w z p R L := by
  rw [mass ha hl hn]
  unfold tSum sSum
  simp only [Finset.mul_sum, ←sum_add_distrib]
  apply sum_congr rfl
  intro g hg
  exact massAt_balance (Nat.le_trans (Nat.le_of_lt_succ (mem_range.mp hg)) ha) hn
 rw [h.1,h.2] at hb
 omega

theorem largeA : sSum 144500 63000 15903 28475 31807 182707 = 746118811342574411 ∧ tSum 144500 63000 15903 28475 31807 182707 = 64000266958796262056816 :=
 verify (by decide) (by decide +kernel) (by decide) (by decide)

theorem largeB : sSum 144500 63000 18369 25880 36738 182707 = 775187869351475838 ∧ tSum 144500 63000 18369 25880 36738 182707 = 66435551389497951632630 :=
 verify (by decide) (by decide +kernel) (by decide) (by decide)

theorem largeI : sSum 144500 63000 15903 25880 31807 182707 = 737193313933627061 ∧ tSum 144500 63000 15903 25880 31807 182707 = 63219793085840810592026 :=
 verify (by decide) (by decide +kernel) (by decide) (by decide)

theorem smallA : sSum 7619 3284 840 1481 1680 9622 = 5649050756309 ∧ tSum 7619 3284 840 1481 1680 9622 = 25509078236670231 :=
 verify (by decide) (by decide +kernel) (by decide) (by decide)

theorem smallB : sSum 7619 3284 955 1320 1910 9622 = 5790815968894 ∧ tSum 7619 3284 955 1320 1910 9622 = 26125915601696653 :=
 verify (by decide) (by decide +kernel) (by decide) (by decide)

theorem smallI : sSum 7619 3284 840 1320 1680 9622 = 5552339772569 ∧ tSum 7619 3284 840 1320 1680 9622 = 25064473086135301 :=
 verify (by decide) (by decide +kernel) (by decide) (by decide)

end Aster71.Bevel.Tilt.SharedMoments
end
