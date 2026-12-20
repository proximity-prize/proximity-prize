import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.SliceScan7049
import ProximityPrize.SubmissionLower.Anchor25QCertCore
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Plucker.Sliced
open Finset
open scoped BigOperators
noncomputable section

open Koala7000.TriNodeRank (triCount triDegreeSum triIndexSum triRank)
open Koala7000.Anchor25QCert (statsWU statsWU_eq buildWUTables rankFromTables rankFromTables_eq_triRank)
open Koala7000.MiddleBanks (BankRow rowCheck skewCheck T7000 b7000 p7000 n7000 saved margin passes)

def rankFast (s d w u : ℕ) :=
  let q := buildWUTables w u
  rankFromTables q.1 q.2 d w s

def support (d w u : ℕ) : ℕ × ℕ × ℕ :=
  let y := statsWU d w u
  (y.1, y.2.1, y.2.2.1)

structure Data (s d w u tc td ti tr : ℕ) : Prop where
  width : w ≤ d
  shift : s < 1024
  shape : support d w u = (tc,td,ti)
  rank : rankFast s d w u = tr

def endpoint (s n z tc td ti tr h : ℕ) : Bool :=
  Nat.ble (n*((b7000+h)*td+n7000*tr)+1) (n*(s*T7000*tc+ti)+h*z)

def valid (lo hi l A s d w n z tc td ti tr : ℕ) : Bool :=
  Nat.ble (A+1) p7000 &&
  Nat.ble 1 (s*T7000+l*lo*(d+w)) &&
  Nat.ble (s*T7000+l*hi*(d+w)+1) p7000 &&
  endpoint s n z tc td ti tr lo &&
  endpoint s n z tc td ti tr hi

lemma certify {s d w u g B tc td ti tr lo hi l A n z z' : ℕ}
    (dt : Data s d w u tc td ti tr) (hz : z ≤ z')
    (hv : valid lo hi l A s d w n z tc td ti tr = true) :
    passes lo hi l A n z' ⟨s,d,w,w,u,g,B⟩ := by
  let r : BankRow := ⟨s,d,w,w,u,g,B⟩
  simp only [valid, endpoint, Bool.and_eq_true, Nat.ble_eq] at hv
  obtain ⟨⟨⟨⟨hA,hlo⟩,hhi⟩,ha⟩,hb⟩ := hv
  obtain ⟨hw,hS,hc,hr⟩ := dt
  unfold support at hc
  rw [statsWU_eq] at hc
  simp only [Prod.mk.injEq] at hc
  unfold rankFast at hr
  change rankFromTables _ _ _ _ _ = _ at hr
  rw [rankFromTables_eq_triRank hw hS] at hr
  have pos (j : ℕ) (hj : n*((b7000+j)*td+n7000*tr)+1 ≤ n*(s*T7000*tc+ti)+j*z) :
      0 < margin r n z' j := by
    have ht := Int.ofNat_le.mpr (hj.trans (Nat.add_le_add_left (Nat.mul_le_mul_left j hz) _))
    simp only [margin, r, hc.1, hc.2.1, hc.2.2, hr]
    push_cast at ht ⊢
    linarith only [ht]
  intro h hl hh
  have hp : K1.p = p7000 := rfl
  have h1 := Nat.mul_le_mul_right (d+w) (Nat.mul_le_mul_left l hl)
  have h2 := Nat.mul_le_mul_right (d+w) (Nat.mul_le_mul_left l hh)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hlo (Nat.add_le_add_left h1 _)
  · exact lt_of_le_of_lt (Nat.add_le_add_left h2 _) hhi
  · by_cases e : h = hi
    · exact e.symm ▸ pos hi hb
    have he : ((hi : ℤ) - lo) * margin r n z' h =
        ((hi : ℤ) - h) * margin r n z' lo + ((h : ℤ) - lo) * margin r n z' hi := by
      unfold margin
      push_cast
      ring
    apply pos_of_mul_pos_right _ (by omega : (0 : ℤ) ≤ (hi : ℤ) - lo)
    rw [he]
    exact add_pos_of_pos_of_nonneg (mul_pos (by omega) (pos lo ha)) (mul_nonneg (by omega) (pos hi hb).le)

theorem ordinary {s d w u g B tc td ti tr lo hi l y : ℕ}
    (dt : Data s d w u tc td ti tr)
    (hy : y ≤ total B (d+w) d w w u g)
    (hv : valid lo hi l B s d w (B+1) (l*y) tc td ti tr = true) :
    rowCheck lo hi l ⟨s,d,w,w,u,g,B⟩ :=
  certify dt (Nat.mul_le_mul_left l hy) hv

theorem paired {s d w u g B tc td ti tr lo hi M m y z : ℕ}
    (dt : Data s d w u tc td ti tr)
    (hy : y ≤ total M (d+w) d w w u m)
    (hz : z ≤ total B (d+w) d w w u g)
    (hv : valid lo hi 2 M s d w ((M+1)*(B+1)) ((B+1)*y + (M+1)*z) tc td ti tr = true) :
    skewCheck lo hi M m ⟨s,d,w,w,u,g,B⟩ :=
  certify dt (Nat.add_le_add (Nat.mul_le_mul_left _ hy) (Nat.mul_le_mul_left _ hz)) hv

end
end Koala7000.Plucker.Sliced
