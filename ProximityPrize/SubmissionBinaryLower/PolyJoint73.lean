import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower.DE.utT
open Fq
abbrev Part:=ℕ×ℕ×BF64
abbrev Table:=List Part
def ins(i j:ℕ)(a:BF64):Table->Table
 | []=>[(i,j,a)]
 | (u,v,b)::t=>
  bif Nat.beq i u && Nat.beq j v then
   let c:=a+b
   bif Nat.beq c.toBitVec.toNat 0 then t else (i,j,c)::t
  else bif Nat.blt i u || (Nat.beq i u && Nat.blt j v) then (i,j,a)::(u,v,b)::t
  else (u,v,b)::ins i j a t
def join:Table->Table->Table
 | [],t=>t
 | (i,j,a)::s,t=>ins i j a (join s t)
def ejT(i j:ℕ)(a:BF64)(t:Table):Table:=
 t.map fun(u,v,b)=>(i+u,j+v,Ts.apU a b)
def times:Table->Table->Table
 | [],_=>[]
 | (i,j,a)::s,t=>join (ejT i j a t) (times s t)
def bow(t:Table):Table:=t.map fun(u,v,b)=>(u+u,v+v,Ts.apU b b)
variable {F:Type} [Field F](η:BF64 →+* F)(x y:F)
def amk:Table->F
 | []=>0
 | (i,j,a)::t=>η a*x^i*y^j+amk t
private lemma ia9{c:BF64}(h:c.toBitVec.toNat=0):c=0:=by
 apply BF64.toBitVec_injective
 apply BitVec.eq_of_toNat_eq
 simpa using h
lemma i9f(i j:ℕ)(a:BF64)(t:Table):
 amk η x y (ins i j a t)=η a*x^i*y^j+amk η x y t:=by
 induction t with
 | nil=>simp[ins,amk]
 | cons h t ih=>
  obtain⟨u,v,b⟩:=h
  rw[ins]
  cases h1:(Nat.beq i u && Nat.beq j v)
  ·simp only[cond_false]
   cases h2:(Nat.blt i u || (Nat.beq i u && Nat.blt j v))
   ·simp only[cond_false,amk,ih,add_left_comm]
   ·simp only[cond_true,amk]
  ·simp only[cond_true,Bool.and_eq_true,Nat.beq_eq] at h1 ⊢
   obtain⟨rfl,rfl⟩:=h1
   cases h3:Nat.beq (a+b).toBitVec.toNat 0
   ·simp only[cond_false,amk,map_add,add_mul,add_mul,add_assoc]
   ·simp only[cond_true]
    have z:a+b=0:=ia9 (Nat.eq_of_beq_eq_true h3)
    rw[amk,<-add_assoc,<-add_mul,<-add_mul,<-map_add,z,map_zero,zero_mul,zero_mul,zero_add]
lemma join_eq(s t:Table):
 amk η x y (join s t)=amk η x y s+amk η x y t:=by
 induction s with
 | nil=>simp[join,amk]
 | cons h s ih=>
  obtain⟨i,j,a⟩:=h
  rw[join,i9f,amk,ih,add_assoc]
lemma i1L(i j:ℕ)(a:BF64)(t:Table):
 amk η x y (ejT i j a t)=η a*x^i*y^j*amk η x y t:=by
 induction t with
 | nil=>simp[ejT,amk]
 | cons h t ih=>
  obtain⟨u,v,b⟩:=h
  change amk η x y ((i+u,j+v,Ts.apU a b)::ejT i j a t)=_
  rw[Ts.aqJ,amk,amk,ih,map_mul,pow_add,pow_add]
  ring
lemma bsP(s t:Table):
 amk η x y (times s t)=amk η x y s*amk η x y t:=by
 induction s with
 | nil=>simp[times,amk]
 | cons h s ih=>
  obtain⟨i,j,a⟩:=h
  rw[times,join_eq,i1L,amk,ih,add_mul]
lemma bGy[CharP F 2](s:Table):
 amk η x y (bow s)=amk η x y s^2:=by
 induction s with
 | nil=>simp[bow,amk]
 | cons h t ih=>
  obtain⟨i,j,a⟩:=h
  change amk η x y ((i+i,j+j,Ts.apU a a)::bow t)=_
  rw[Ts.aqJ,amk,amk,ih,map_mul,pow_add,pow_add,add_pow_char _ _ 2]
  ring
