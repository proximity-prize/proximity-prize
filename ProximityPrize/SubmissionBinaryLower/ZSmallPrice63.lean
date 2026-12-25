import ProximityPrize.SubmissionBinaryLower.ZFlat63
import ProximityPrize.SubmissionBinaryLower.ZFlat64
import ProximityPrize.SubmissionBinaryLower.ZMiss63
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet
open scoped Classical BigOperators
variable {F:Type} [Field F] [CharP F 2]

private theorem flatSep63 (u:ℕ) (lo:512<u) (hi:u<3200)
 (dv:256∣u) (nh:u≠1024) (ne:u≠2048):
 Function.Injective (fun z:Fin (1+1) × Fin (128+1) × Fin (0+1) × Fin (255+1) =>
   z.1.val*8192+z.2.1.val*u+z.2.2.1.val*0+z.2.2.2.val):=by
 have aux (i j i' j' x x' : ℕ) (li : i ≤ 1) (lxx : x ≤ 255) (lx : x' ≤ 255)
     (h : i * 8192 + j * u + x = i' * 8192 + j' * u + x') (li' : i' ≤ 1) : j ≤ j' := by
   by_contra! neq
   obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le neq.le
   rw [hv, add_mul] at h
   have sm : v ≤ 11 := by
     by_contra! bad
     have bound : 12 * 768 ≤ v * u := Nat.mul_le_mul bad (by omega)
     omega
   have big : 1 ≤ v := by omega
   interval_cases v <;> omega
 rintro ⟨i, j, k, x⟩ ⟨i', j', k', x'⟩ eq
 simp only [Nat.mul_zero, add_zero] at eq
 have jj := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have jj' := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw [le_antisymm jj jj'] at eq
 ext <;> dsimp only <;> omega

private def smallCert64:Pole53.Certificate 7 1 high6:=
 ⟨[elt 2562227299748795566],
  [elt 7162794615518869917],by decide,by decide,by decide +kernel,by decide +kernel⟩

theorem massPrice63 [IsAlgClosed F] (high:JointPrice62 F):MassPrice63 F:=by
 intro S η p f R joint
 have d:=f.top
 by_cases hi:8192<S.U.natDegree
 ·have b:=high f joint hi
  omega
 by_cases med:3200≤S.U.natDegree
 ·by_cases sm:R.card≤1056
  ·omega
  have cut:=Narrow62.dualLayers1 η f 1024 32 132 256 ((9216+132*S.U.natDegree)/256)
    (by omega) (by decide) (by decide) (by omega) (by decide)
    (Narrow62.pass62 η f joint med (by omega) 1024 (by omega) (by omega))
  have c:=cut_card cut joint
  omega
 by_cases ep:0<S.e.natDegree
 ·have hd:(linear η high6).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  have cut:Cut S ((8319+140*S.U.natDegree)/256):=
   Frame.poleCut53 η smallCert64 f hd ep 1 127 12 140 256 _
    (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
  have c:=cut_card cut joint
  omega
 have ed:S.e.natDegree=0:=by omega
 by_cases tiny:S.U.natDegree≤512
 ·have c:=cut_card (f.direct _ le_rfl) joint
  omega
 by_cases hit:S.U.natDegree=2048
 ·have c:=cut_card (Flat63.price η f ed hit) joint
  omega
 by_cases hit2:S.U.natDegree=1024
 ·have c:=cut_card (Flat64.price η f ed hit2) joint
  omega
 have cc:0+max 0 p.natDegree≤12:=by omega
 obtain ⟨u,v⟩:=f.axes ed (T:=S.U.natDegree) (by omega) cc
 have cut : Cut S ((8447 + 128 * S.U.natDegree) / 246) := by
   apply grid u v (flat S) 1 128 0 255 246 _ (by decide) (by rw [f.len]; decide)
   · exact flatSep63 _ (by omega) (by omega) (by omega) hit2 hit
   · omega
   · decide
 have c:=cut_card cut joint
 omega
end ProximityPrize.SubmissionBinaryLower.B6445Zero
