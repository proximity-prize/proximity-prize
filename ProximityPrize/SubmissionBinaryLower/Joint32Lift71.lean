import ProximityPrize.SubmissionBinaryLower.LevelBalance71
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.LowBalance71
open Polynomial B6444Field
open scoped Classical BigOperators
noncomputable section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
variable {S:Source K} {p:K[X]}
private def pivot32x71:Pole53.Certificate 6 1 high5:=
 ⟨[elt 17935413881576224609],[elt 7637366165016058373],
  by decide,by decide,by decide +kernel,by decide +kernel⟩
local notation "emb" => (algebraMap BF64 K)
local notation "Hi" => linear emb high5
local notation "Lo" => linear emb low5
private theorem separate32 (u:ℕ) (lo:1472≤u) (hi:u≤2432)
 (dv:128∣u) (ne:u≠2048):
 Function.Injective (fun z:Fin (1+1) × Fin (73+1) × Fin (0+1) × Fin (127+1) =>
   z.1.val*16384+z.2.1.val*u+z.2.2.1.val*0+z.2.2.2.val):=by
 have aux (i j i' j' x x' : ℕ) (li : i ≤ 1) (lxx : x ≤ 127) (lx : x' ≤ 127)
     (h : i * 16384 + j * u + x = i' * 16384 + j' * u + x') (li' : i' ≤ 1) : j ≤ j' := by
   by_contra! neq
   obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le neq.le
   rw [hv, add_mul] at h
   have sm : v ≤ 11 := by
     by_contra! bad
     have bound : 12 * 1472 ≤ v * u := Nat.mul_le_mul bad lo
     omega
   have big : 1 ≤ v := by omega
   interval_cases v <;> omega
 rintro ⟨i, j, k, x⟩ ⟨i', j', k', x'⟩ eq
 simp only [Nat.mul_zero, add_zero] at eq
 have jj := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have jj' := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw [le_antisymm jj jj'] at eq
 ext <;> dsimp only <;> omega

theorem joint32x71 (f:Frame S 128 16384 Hi Lo p) (sep:S.U.Separable)
  (lo:1472≤S.U.natDegree) (hi:S.U.natDegree≤7040)
  (ex:S.U.natDegree=2048 → S.e.natDegree≠0) :
  ∃ M:ℕ,Witness S M ∧ 128*M≤17408+68*S.U.natDegree:=by
 have hd:(Hi).natDegree=16384:=linear_degree emb high5 14 degreeCheck67high5.1 degreeCheck67high5.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 by_cases low:S.U.natDegree≤2432
 ·have start:∃ M:ℕ,Witness S M ∧ M+304<S.U.natDegree:=by
   by_cases ep:0<S.e.natDegree
   ·let M:=(16447+83*S.U.natDegree)/128
    have cut:Cut S M:=Frame.poleCut53 emb pivot32x71 f hd ep 1 63 19 83 128 _
     (by decide) (by decide) (by omega) (by decide) (by decide) (by unfold M;omega) (by decide)
    exact ⟨M,f.witness cut,by unfold M;omega⟩
   have ed:S.e.natDegree=0:=by omega
   have ne:S.U.natDegree≠2048:=fun e=>ex e ed
   have cheap:0+max 0 p.natDegree≤19:=by omega
   obtain ⟨u,v⟩:=f.axes ed (T:=S.U.natDegree) (by omega) cheap
   let M:=(16511+73*S.U.natDegree)/128
   have cut:Cut S M:=by
    apply grid u v (flat S) 1 73 0 127 128 _ (by decide) (by rw[f.len] <;> decide)
    ·exact separate32 _ lo low (by omega) ne
    ·unfold M;omega
    ·decide
   exact ⟨M,f.witness cut,by unfold M;omega⟩
  obtain ⟨M,w,room⟩:=start
  let T:=(16688+68*S.U.natDegree)/128
  have v:=f.layer64 sep hd w 19 304 68 128 T (by omega) room (by unfold T;omega)
    (by decide) (by decide) (by unfold T;omega) (by decide)
  exact ⟨T,v,by unfold T;omega⟩
 obtain ⟨M,w,room⟩:=f.midRange68 sep (by omega) hi
 let T:=(16824+72*S.U.natDegree)/128
 have v:=f.layer64 sep hd w 55 440 72 128 T (by omega) (by omega) (by unfold T;omega)
   (by decide) (by decide) (by unfold T;omega) (by decide)
 let B:=(17264+68*S.U.natDegree)/128
 have t:=f.layer64 sep hd v 55 880 68 128 B (by omega) (by unfold T;omega) (by unfold B;omega)
   (by decide) (by decide) (by unfold B;omega) (by decide)
 exact ⟨B,t,by unfold B;omega⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.LowBalance71
