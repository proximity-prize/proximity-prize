import ProximityPrize.SubmissionBinaryLower.BinPack35
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utN
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
local notation "Ix" => Fin 5 ⊕ Fin 2
end
end ProximityPrize.SubmissionBinaryLower.ucG.utN
end
section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw
abbrev Part := ℕ × ℕ × BF64
abbrev Table := List Part
def ins (i j:ℕ) (a:BF64) : Table → Table
 | [] => [(i,j,a)]
 | (u,v,b)::t =>
  if i=u ∧ j=v then
   if a+b=0 then t else (i,j,a+b)::t
  else if i<u ∨ (i=u ∧ j<v) then (i,j,a)::(u,v,b)::t
  else (u,v,b)::ins i j a t
def join : Table → Table → Table
 | [],t => t
 | (i,j,a)::s,t => ins i j a (join s t)
def zoom (i j:ℕ) (a:BF64) (t:Table):Table :=
 t.map fun (u,v,b) => (i+u,j+v,FastBF64.fastMul a b)
def times : Table → Table → Table
 | [],_ => []
 | (i,j,a)::s,t => join (zoom i j a t) (times s t)
def twice (t:Table):Table:=t.map fun (u,v,b) => (u+u,v+v,FastBF64.fastSq b)
variable {F:Type} [Field F] (η:BF64 →+* F) (x y:F)
def atPoint : Table → F
 | [] => 0
 | (i,j,a)::t => η a*x^i*y^j+atPoint t
theorem ins_eq (i j:ℕ) (a:BF64) (t:Table) :
 atPoint η x y (ins i j a t)=η a*x^i*y^j+atPoint η x y t:=by
 induction t with
 | nil => simp[ins,atPoint]
 | cons h t ih =>
  obtain ⟨u,v,b⟩:=h
  rw[ins]
  split
  ·rename_i h
   obtain ⟨rfl,rfl⟩:=h
   split
   ·rename_i z
    rw[atPoint,←add_assoc,←add_mul,←add_mul,←map_add,z,map_zero,zero_mul,zero_mul,zero_add]
   ·rw[atPoint,atPoint,map_add,add_mul,add_mul,add_assoc]
  ·split
   ·rw[atPoint]
   ·rw[atPoint,atPoint,ih,add_left_comm]
theorem join_eq (s t:Table) :
 atPoint η x y (join s t)=atPoint η x y s+atPoint η x y t:=by
 induction s with
 | nil => simp[join,atPoint]
 | cons h s ih =>
  obtain ⟨i,j,a⟩:=h
  rw[join,ins_eq,atPoint,ih,add_assoc]
theorem zoom_eq (i j:ℕ) (a:BF64) (t:Table) :
 atPoint η x y (zoom i j a t)=η a*x^i*y^j*atPoint η x y t:=by
 induction t with
 | nil => simp[zoom,atPoint]
 | cons h t ih =>
  obtain ⟨u,v,b⟩:=h
  change atPoint η x y ((i+u,j+v,FastBF64.fastMul a b)::zoom i j a t)=_
  rw [FastBF64.fastMul_eq]
  rw[atPoint,atPoint,ih,map_mul,pow_add,pow_add]
  ring
theorem times_eq (s t:Table) :
 atPoint η x y (times s t)=atPoint η x y s*atPoint η x y t:=by
 induction s with
 | nil => simp[times,atPoint]
 | cons h s ih =>
  obtain ⟨i,j,a⟩:=h
  rw[times,join_eq,zoom_eq,atPoint,ih,add_mul]
theorem twice_eq [CharP F 2] (s:Table) :
 atPoint η x y (twice s)=atPoint η x y s^2:=by
 induction s with
 | nil => simp[twice,atPoint]
 | cons h t ih =>
  obtain ⟨i,j,a⟩:=h
  change atPoint η x y ((i+i,j+j,FastBF64.fastSq a)::twice t)=_
  rw [FastBF64.fastSq_eq, _root_.sq]
  rw[atPoint,atPoint,ih,map_mul,pow_add,pow_add,add_pow_char _ _ 2]
  ring
end ProximityPrize.SubmissionBinaryLower.ucG.utT
end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem Frame.uCMz (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=1536):Cut S 532:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=1536) (c:=3) (by omega) (by omega)
 apply grid u v (flat S) 2 164 0 489 489 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+3*j.val=8*i'.val+3*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.uAzf (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=2560):Cut S 560:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=2560) (c:=5) (by omega) (by omega)
 apply grid u v (flat S) 4 104 0 505 505 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+5*j.val=8*i'.val+5*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.uCM0 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=3072):Cut S 1048:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=3072) (c:=6) (by omega) (by omega)
 apply grid u v (flat S) 2 165 0 984 492 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:4*i.val+3*j.val=4*i'.val+3*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.uAzg (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=3584):Cut S 596:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=3584) (c:=7) (by omega) (by omega)
 apply grid u v (flat S) 6 78 0 511 511 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+7*j.val=8*i'.val+7*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.uCM1 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=4608):Cut S 640:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=4608) (c:=9) (by omega) (by omega)
 apply grid u v (flat S) 8 64 0 504 512 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+9*j.val=8*i'.val+9*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.uCMw (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=5120):Cut S 1088:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=5120) (c:=10) (by omega) (by omega)
 apply grid u v (flat S) 4 104 0 1010 505 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:4*i.val+5*j.val=4*i'.val+5*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.uCMx (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=5632):Cut S 692:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=5632) (c:=11) (by omega) (by omega)
 apply grid u v (flat S) 10 55 0 511 507 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+11*j.val=8*i'.val+11*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.uCMy (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=6144):Cut S 2080:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=6144) (c:=12) (by omega) (by omega)
 apply grid u v (flat S) 2 166 0 1980 495 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:2*i.val+3*j.val=2*i'.val+3*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.uAg4 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=6656):Cut S 752:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=6656) (c:=13) (by omega) (by omega)
 apply grid u v (flat S) 12 50 0 511 508 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+13*j.val=8*i'.val+13*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.uAg5 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=7168):Cut S 1144:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=7168) (c:=14) (by omega) (by omega)
 apply grid u v (flat S) 6 78 0 1022 511 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:4*i.val+7*j.val=4*i'.val+7*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.uAg6 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=7680):Cut S 821:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=7680) (c:=15) (by omega) (by omega)
 apply grid u v (flat S) 14 47 0 510 510 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+15*j.val=8*i'.val+15*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
abbrev I := Fin 5 ⊕ Fin 3
noncomputable def orb (q:F[X]):I → F[X]:=
 orbit 4 2 (linear η low7+q^(2^9)) (linear η high7+q)
def err (i j:ℕ):F:=
 (if i=j then x^(2^j) else 0) + (if i=j+1 then y^(2^j) else 0)
theorem extract (q:F[X]) (dq:q.natDegree≤2) (i j:ℕ):
 ((q^(2^9))^(2^j)).coeff (2^(9+i)) =
 err (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) i j:=by
 unfold err
 rw[←pow_mul,←pow_add]
 have co (n:ℕ): (q^(2^(9+j))).coeff (n*2^(9+j)) = q.coeff n^(2^(9+j)):=by
  rw[←map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),
   iterateFrobenius_def]
 by_cases h:i=j
 ·subst i
  simpa only[one_mul,ite_true,ite_false,Nat.left_eq_add,one_ne_zero,
   add_zero,pow_add,pow_mul] using co 1
 rw[if_neg h]
 by_cases g:i=j+1
 ·subst i
  rw[if_pos rfl,zero_add,←Nat.add_assoc,pow_succ',co 2,pow_add,pow_mul]
 rw[if_neg g,zero_add]
 rcases lt_or_gt_of_ne h with l|l
 ·by_contra ne
  obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
  have nz:r≠0:=by intro hz;rw[hz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^(9+i)).ne' hr
  have lt:2^(9+i)<2^(9+j):=Nat.pow_lt_pow_right (by decide) (by omega)
  have:=Nat.le_mul_of_pos_left (2^(9+j)) (Nat.pos_of_ne_zero nz)
  omega
 ·apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_pow]
  have le:q.natDegree*2^(9+j)≤2*2^(9+j):=Nat.mul_le_mul_right _ dq
  rw[←pow_succ'] at le
  rw[Nat.mul_comm]
  exact le.trans_lt (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show 9+j+1<9+i by omega))
theorem quiet (q:F[X]) (dq:q.natDegree≤2) (j:Fin 3) (k:ℕ) (le:4≤k):
 (q^(2^j.val)).coeff (2^k)=0:=by
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_pow]
 have a:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j.val≤2 by omega)
 have b:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) le
 have:=Nat.mul_le_mul a dq
 omega
theorem base (q:F[X]) (dq:q.natDegree≤2) (v:I → F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64) (len:w.length=5):
 ∑ j,v j*η (dot 4 w (labels 4 2 low7 high7 j))=0:=by
 have h:=congrArg (readVec η 4 w) hz
 rw[read_zero,read_sum] at h
 refine Eq.trans (Finset.sum_congr rfl ?_) h
 intro j _
 rw[read_scale,←ui0]
 congr 1
 apply read_agree
 intro k lo hi
 symm
 rcases j with j|j
 ·rw[orb,orbit,labels,←ujc,add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
  by_contra ne
  rw[←pow_mul,Nat.mul_comm,pow_mul] at ne
  obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
  have nz:r≠0:=by intro hz;rw[hz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^k).ne' hr
  have:=Nat.le_mul_of_pos_left (2^9) (Nat.pos_of_ne_zero nz)
  have low:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show k<9 by omega)
  omega
 ·rw[orb,orbit,labels,←ujc,add_pow_char_pow _ _ 2,coeff_add,quiet q dq j k lo,add_zero]
def offset : I → ℕ → F
 | .inl j,k => err x y k j.val
 | .inr _,_ => 0
def fixTerm (k:ℕ) (w:List BF64) (j:I):BF64 :=
 dot 4 w (labels 4 2 low7 high7 j) + atIndex (labels 4 2 low7 high7 j) (9+k)
theorem late (q:F[X]) (dq:q.natDegree≤2) (v:I → F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64) (len:w.length=5) (k:ℕ):
 ∑ j,v j*(η (fixTerm k w j)+offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) j k)=0:=by
 have h:=congrArg (fun p:F[X] => p.coeff (2^(9+k))) hz
 rw[coeff_zero,finsetSum_coeff] at h
 have h0:=base η q dq v hz w len
 have h1:=congrArg₂ (·+·) h0 h
 rw[zero_add,←Finset.sum_add_distrib] at h1
 refine Eq.trans (Finset.sum_congr rfl ?_) h1
 intro j _
 rw[coeff_C_mul,←mul_add,fixTerm,map_add,add_assoc]
 congr 2
 rcases j with j|j
 ·rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    extract q dq,offset]
 ·rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    quiet q dq j (9+k) (by omega),offset]
end ProximityPrize.SubmissionBinaryLower.ucG.utT
end
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
private def c0:List BF64:=[elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 6599959795977431681, elt 6318006798845402184, elt 9920348466408400594, elt 12386826283731707369, elt 2627256842609167987, elt 16505615542411941983]
private theorem eqc0:labels 4 2 low7 high7 (Sum.inl 0)=c0:=by decide +kernel
private def c1:List BF64:=[0, elt 9158326827523393227, elt 6482736654892209697, elt 15876300802673912100, elt 13381561737605908189, elt 16992344487832168176, elt 9497451841950448962, elt 13830569347276752923, elt 2927571725181025902, elt 6465835359994121592]
private theorem eqc1:labels 4 2 low7 high7 (Sum.inl 1)=c1:=by decide +kernel
private def c2:List BF64:=[0, 0, elt 13853645106257191410, elt 17908870440224204909, elt 2969542794763813517, elt 11875116620339056907, elt 789391445589156737, elt 15286385353061923909, elt 13060815038639359912, elt 7752938063327597967, elt 16851890254278694235]
private theorem eqc2:labels 4 2 low7 high7 (Sum.inl 2)=c2:=by decide +kernel
private def c3:List BF64:=[0, 0, 0, elt 8090118790907838002, elt 4959244458758202839, elt 8853641157121574737, elt 12242529151800618435, elt 1728827783438920413, elt 4512669367666593824, elt 13240499667915595434, elt 14980625566574664329, elt 6907510793186970840]
private theorem eqc3:labels 4 2 low7 high7 (Sum.inl 3)=c3:=by decide +kernel
private def c4:List BF64:=[0, 0, 0, 0, elt 15421980679815327348, elt 11593156244546491913, elt 15127147055285575873, elt 13514467798652784003, elt 6616145302695307258, elt 7303409578921105435, elt 16394756586811552425, elt 8574937998528191147, elt 12399655958283915419]
private theorem eqc4:labels 4 2 low7 high7 (Sum.inl 4)=c4:=by decide +kernel
private def c5:List BF64:=[elt 7749400760350612682, elt 1996493105157908309, elt 17414174628332667191, elt 3175425424908977877, elt 15607252919758498888, elt 1556635814323292854, elt 14975067897373785197, elt 14708047315811519506, elt 42203700401925416, elt 11358436996113392820, elt 17277542053276244951, elt 1584895018686421264, 1]
private theorem eqc5:labels 4 2 low7 high7 (Sum.inr 0)=c5:=by decide +kernel
private def c6:List BF64:=[0, elt 10350846048616532803, elt 6408802207450598605, elt 1394355242559128147, elt 3108625154537852106, elt 4073375863315135197, elt 6610380169721169096, elt 7445710693482303179, elt 7143937695300394226, elt 4990726079222186732, elt 11060270376076309754, elt 1950452029663107071, elt 840203972272512263, 1]
private theorem eqc6:labels 4 2 low7 high7 (Sum.inr 1)=c6:=by decide +kernel
private def c7:List BF64:=[0, 0, elt 10831700162888645672, elt 12520946048692256141, elt 6499741950313146293, elt 3163616784797158899, elt 8108592117424070881, elt 16764069514853605424, elt 15602645750351760181, elt 10193398186043413672, elt 11578650651619446560, elt 11082109901165224450, elt 644677884509234062, elt 4824954489184847634, 1]
private theorem eqc7:labels 4 2 low7 high7 (Sum.inr 2)=c7:=by decide +kernel
def d0:List BF64:=[elt 7508109156321067418, elt 11505206715342241041, elt 8902598769501723326, elt 1991618987265968931, elt 12474675494218680404]
theorem uAbG: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 0)) = 1:=by rw[eqc0];decide +kernel
theorem uAbH: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAbI: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAbJ: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAbK: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAbL: dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 1074522060908590840:=by rw[eqc5];decide +kernel
theorem uAbM: dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 387041488522666014:=by rw[eqc6];decide +kernel
theorem uAbN: dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 5045339243370053203:=by rw[eqc7];decide +kernel
def d1:List BF64:=[elt 6977944686524177409, elt 11703199559019040049, elt 6387695519829104994, elt 10360993591024852846, elt 15042874990945583187]
theorem uAbW: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAbX: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 1)) = 1:=by rw[eqc1];decide +kernel
theorem uAbY: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAbZ: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAba: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAbb: dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 9171667138452022502:=by rw[eqc5];decide +kernel
theorem uAbc: dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 8337153309588274670:=by rw[eqc6];decide +kernel
theorem uAbd: dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 8339226412449236583:=by rw[eqc7];decide +kernel
def d2:List BF64:=[elt 605471377524013018, elt 11375532132604797410, elt 723527083175008823, elt 10460689228164451209, elt 14139411946956898405]
theorem uAbe: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAbf: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAbg: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 2)) = 1:=by rw[eqc2];decide +kernel
theorem uAbh: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAbi: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAbj: dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 7881991909562764362:=by rw[eqc5];decide +kernel
theorem uAbk: dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 622622259724323154:=by rw[eqc6];decide +kernel
theorem uAbl: dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 12458551827283060433:=by rw[eqc7];decide +kernel
def d3:List BF64:=[elt 16584818996523594752, elt 4648404642227552345, elt 16710182663629237937, elt 18190095229412298150, elt 14261429130019414993]
theorem uAbm: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAbn: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAbo: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAbp: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 3)) = 1:=by rw[eqc3];decide +kernel
theorem uAbq: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAbr: dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 17853402738240792278:=by rw[eqc5];decide +kernel
theorem uAbs: dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 7174997710184244808:=by rw[eqc6];decide +kernel
theorem uAbt: dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 2434451355739278868:=by rw[eqc7];decide +kernel
def d4:List BF64:=[elt 4400534302390314104, elt 10994365004793167553, elt 16092258961304662632, elt 16782488621550602170, elt 15071013929665536704]
theorem uAbu: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAbv: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAbw: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAbx: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAby: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 4)) = 1:=by rw[eqc4];decide +kernel
theorem uAbz: dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 12691879768217242245:=by rw[eqc5];decide +kernel
theorem uAb0: dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 15050033436942468185:=by rw[eqc6];decide +kernel
theorem uAb1: dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 2548378003630840658:=by rw[eqc7];decide +kernel
def d5:List BF64:=[elt 13089480659253527323, elt 6407557320309844142, elt 6262018643908607594, elt 3467115133137777598, elt 1919878330248036810]
theorem uAb2: fixTerm 0 d5 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAb3: fixTerm 0 d5 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAb4: fixTerm 0 d5 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAb5: fixTerm 0 d5 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAb6: fixTerm 0 d5 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAb7: fixTerm 0 d5 (Sum.inr 0) = elt 4276081777483313158:=by rw[fixTerm,eqc5];decide +kernel
theorem uAb8: fixTerm 0 d5 (Sum.inr 1) = elt 11631685921788281887:=by rw[fixTerm,eqc6];decide +kernel
theorem uAb9: fixTerm 0 d5 (Sum.inr 2) = elt 6749146947720827536:=by rw[fixTerm,eqc7];decide +kernel
def d6:List BF64:=[elt 9527236712639112750, elt 14382000947623307367, elt 12811585959477159604, elt 3307063009952941559, elt 17184614032135523694]
theorem uAcA: fixTerm 1 d6 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcB: fixTerm 1 d6 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAcC: fixTerm 1 d6 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcD: fixTerm 1 d6 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcE: fixTerm 1 d6 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcF: fixTerm 1 d6 (Sum.inr 0) = elt 13765756526496780116:=by rw[fixTerm,eqc5];decide +kernel
theorem uAcG: fixTerm 1 d6 (Sum.inr 1) = elt 6141881015745780695:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcH: fixTerm 1 d6 (Sum.inr 2) = elt 8237651819292886876:=by rw[fixTerm,eqc7];decide +kernel
def d7:List BF64:=[elt 2154201674943553927, elt 17684801807154415740, elt 10534009611197322754, elt 648053369219133917, elt 3596142494551758754]
theorem uAcI: fixTerm 2 d7 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcJ: fixTerm 2 d7 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAcK: fixTerm 2 d7 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcL: fixTerm 2 d7 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcM: fixTerm 2 d7 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcN: fixTerm 2 d7 (Sum.inr 0) = elt 278913601479106957:=by rw[fixTerm,eqc5];decide +kernel
theorem uAcO: fixTerm 2 d7 (Sum.inr 1) = elt 10703953886579992834:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcP: fixTerm 2 d7 (Sum.inr 2) = elt 13711180820464102358:=by rw[fixTerm,eqc7];decide +kernel
def d8:List BF64:=[elt 10163571610037929207, elt 11386574414442164955, elt 15001636223876290464, elt 12733602035519159617, elt 545695027621180344]
theorem uAcQ: fixTerm 3 d8 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcR: fixTerm 3 d8 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAcS: fixTerm 3 d8 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcT: fixTerm 3 d8 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcU: fixTerm 3 d8 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcV: fixTerm 3 d8 (Sum.inr 0) = elt 2767132655175459316:=by rw[fixTerm,eqc5];decide +kernel
theorem uAcW: fixTerm 3 d8 (Sum.inr 1) = elt 335114514466586329:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcX: fixTerm 3 d8 (Sum.inr 2) = elt 2275674601716742599:=by rw[fixTerm,eqc7];decide +kernel
def d9:List BF64:=[0, 0, 0, 0, 0]
theorem uAcY: fixTerm 4 d9 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcZ: fixTerm 4 d9 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAca: fixTerm 4 d9 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcb: fixTerm 4 d9 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcc: fixTerm 4 d9 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcd: fixTerm 4 d9 (Sum.inr 0) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAce: fixTerm 4 d9 (Sum.inr 1) = 1:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcf: fixTerm 4 d9 (Sum.inr 2) = elt 4824954489184847634:=by rw[fixTerm,eqc7];decide +kernel
def d10:List BF64:=[0, 0, 0, 0, 0]
theorem uAbO: fixTerm 5 d10 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAbP: fixTerm 5 d10 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAbQ: fixTerm 5 d10 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAbR: fixTerm 5 d10 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAbS: fixTerm 5 d10 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAbT: fixTerm 5 d10 (Sum.inr 0) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAbU: fixTerm 5 d10 (Sum.inr 1) = 0:=by rw[fixTerm,eqc6];decide +kernel
theorem uAbV: fixTerm 5 d10 (Sum.inr 2) = 1:=by rw[fixTerm,eqc7];decide +kernel
end ProximityPrize.SubmissionBinaryLower.ucG.utT
end
end
