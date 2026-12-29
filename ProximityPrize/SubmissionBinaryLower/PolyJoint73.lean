import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw
abbrev Part := ℕ × ℕ × BF64
abbrev Table := List Part
def ins (i j:ℕ) (a:BF64) : Table -> Table
 | [] => [(i,j,a)]
 | (u,v,b)::t =>
  bif Nat.beq i u && Nat.beq j v then
   let c := a + b
   bif Nat.beq c.toBitVec.toNat 0 then t else (i,j,c)::t
  else bif Nat.blt i u || (Nat.beq i u && Nat.blt j v) then (i,j,a)::(u,v,b)::t
  else (u,v,b)::ins i j a t
def join : Table -> Table -> Table
 | [],t => t
 | (i,j,a)::s,t => ins i j a (join s t)
def zoom (i j:ℕ) (a:BF64) (t:Table):Table :=
 t.map fun (u,v,b) => (i+u,j+v,FastBF64.fastMul a b)
def times : Table -> Table -> Table
 | [],_ => []
 | (i,j,a)::s,t => join (zoom i j a t) (times s t)
def twice (t:Table):Table:=t.map fun (u,v,b) => (u+u,v+v,FastBF64.fastMul b b)
variable {F:Type} [Field F] (η:BF64 →+* F) (x y:F)
def atPoint : Table -> F
 | [] => 0
 | (i,j,a)::t => η a*x^i*y^j+atPoint t
private theorem bf64_eq_zero_of_toNat {c : BF64} (h : c.toBitVec.toNat = 0) : c = 0 := by
 apply BF64.toBitVec_injective
 apply BitVec.eq_of_toNat_eq
 simpa using h
theorem ins_eq (i j:ℕ) (a:BF64) (t:Table) :
 atPoint η x y (ins i j a t)=η a*x^i*y^j+atPoint η x y t:=by
 induction t with
 | nil => simp[ins,atPoint]
 | cons h t ih =>
  obtain ⟨u,v,b⟩:=h
  rw[ins]
  cases h1 : (Nat.beq i u && Nat.beq j v)
  .simp only [cond_false]
   cases h2 : (Nat.blt i u || (Nat.beq i u && Nat.blt j v))
   .simp only [cond_false,atPoint,ih,add_left_comm]
   .simp only [cond_true,atPoint]
  .simp only [cond_true,Bool.and_eq_true,Nat.beq_eq] at h1 ⊢
   obtain ⟨rfl,rfl⟩:=h1
   cases h3 : Nat.beq (a+b).toBitVec.toNat 0
   .simp only [cond_false,atPoint,map_add,add_mul,add_mul,add_assoc]
   .simp only [cond_true]
    have z : a + b = 0 := bf64_eq_zero_of_toNat (Nat.eq_of_beq_eq_true h3)
    rw[atPoint,<-add_assoc,<-add_mul,<-add_mul,<-map_add,z,map_zero,zero_mul,zero_mul,zero_add]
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
  rw[FastBF64.fastMul_eq,atPoint,atPoint,ih,map_mul,pow_add,pow_add]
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
  change atPoint η x y ((i+i,j+j,FastBF64.fastMul a a)::twice t)=_
  rw[FastBF64.fastMul_eq,atPoint,atPoint,ih,map_mul,pow_add,pow_add,add_pow_char _ _ 2]
  ring
end ProximityPrize.SubmissionBinaryLower.ucG.utT
