import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw
abbrev Part:= ℕ × ℕ × BF64
abbrev Table:=List Part
def ins (i j:ℕ) (a:BF64):Table->Table
 | [] => [(i,j,a)]
 | (u,v,b)::t =>
  if i=u/\j=v then
   if a+b=0 then t else (i,j,a+b)::t
  else if i<u\/(i=u/\j<v) then (i,j,a)::(u,v,b)::t
  else (u,v,b)::ins i j a t
def join:Table->Table->Table
 | [],t => t
 | (i,j,a)::s,t => ins i j a (join s t)
def zoom (i j:ℕ) (a:BF64) (t:Table):Table:=
 t.map fun (u,v,b) => (i+u,j+v,a*b)
def times:Table->Table->Table
 | [],_ => []
 | (i,j,a)::s,t => join (zoom i j a t) (times s t)
def twice (t:Table):Table:=t.map fun (u,v,b) => (u+u,v+v,b*b)
variable {F:Type} [Field F] (η:BF64 →+* F) (x y:F)
def kze:Table->F
 | [] => 0
 | (i,j,a)::t => η a*x^i*y^j+kze t
theorem ins_eq (i j:ℕ) (a:BF64) (t:Table) :
 kze η x y (ins i j a t)=η a*x^i*y^j+kze η x y t:=by
 induction t with
 | nil => simp[ins,kze]
 | cons h t ih =>
  obtain ⟨u,v,b⟩:=h
  rw[ins]
  split
  ·rename_i h
   obtain ⟨rfl,rfl⟩:=h
   split
   ·rename_i z
    rw[kze,←add_assoc,←add_mul,←add_mul,←map_add,z,map_zero,zero_mul,zero_mul,zero_add]
   ·rw[kze,kze,map_add,add_mul,add_mul,add_assoc]
  ·split
   ·rw[kze]
   ·rw[kze,kze,ih,add_left_comm]
theorem join_eq (s t:Table) :
 kze η x y (join s t)=kze η x y s+kze η x y t:=by
 induction s with
 | nil => simp[join,kze]
 | cons h s ih =>
  obtain ⟨i,j,a⟩:=h
  rw[join,ins_eq,kze,ih,add_assoc]
theorem zoom_eq (i j:ℕ) (a:BF64) (t:Table) :
 kze η x y (zoom i j a t)=η a*x^i*y^j*kze η x y t:=by
 induction t with
 | nil => simp[zoom,kze]
 | cons h t ih =>
  obtain ⟨u,v,b⟩:=h
  change kze η x y ((i+u,j+v,a*b)::zoom i j a t)=_
  rw[kze,kze,ih,map_mul,pow_add,pow_add]
  ring
theorem times_eq (s t:Table) :
 kze η x y (times s t)=kze η x y s*kze η x y t:=by
 induction s with
 | nil => simp[times,kze]
 | cons h s ih =>
  obtain ⟨i,j,a⟩:=h
  rw[times,join_eq,zoom_eq,kze,ih,add_mul]
theorem twice_eq [CharP F 2] (s:Table) :
 kze η x y (twice s)=kze η x y s^2:=by
 induction s with
 | nil => simp[twice,kze]
 | cons h t ih =>
  obtain ⟨i,j,a⟩:=h
  change kze η x y ((i+i,j+j,a*a)::twice t)=_
  rw[kze,kze,ih,map_mul,pow_add,pow_add,add_pow_char _ _ 2]
  ring
end ProximityPrize.SubmissionBinaryLower.ucG.utT
