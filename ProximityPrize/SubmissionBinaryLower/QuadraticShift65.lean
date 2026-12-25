import ProximityPrize.SubmissionBinaryLower.JointLayer64
set_option Elab.async false
set_option maxHeartbeats 120000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
open B6444Field
open Polynomial hiding leval
local notation (priority := high) "X" => Polynomial.X
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "φ" => (algebraMap BF64 K)
def ψ : BF64 →+* K[X] := ((C:K→+* K[X]).comp φ)
abbrev Code := List (ℕ × BF64)
abbrev Forms := List (List BF64)
def prod {R:Type} [CommRing R] (f:BF64 →+* R) : Forms → R[X]
 | [] => 1
 | a::b => linear f a * prod f b
def lowMul (a b:BF64):BF64:=if b=0 then 0 else if b=1 then a else a*b
theorem lowMul_eq (a b:BF64):lowMul a b=a*b:=by
 unfold lowMul
 split_ifs with h k
 ·rw[h,mul_zero]
 ·rw[k,mul_one]
 rfl
def mix (p:ℕ→BF64) : List BF64 → ℕ → ℕ → BF64
 | [],_,_ => 0
 | a::as,j,i => if j≤ i then lowMul a (p (i-j))+mix p as (j+j) i else 0
def readC : Forms → ℕ → BF64
 | [] => fun i=>if i=0 then 1 else 0
 | a::b => mix (readC b) a 1
def dot (u:Code) (b:Forms) (k:ℕ):BF64:=
 (u.map fun v=>if k≤v.1 then lowMul v.2 (readC b (v.1-k)) else 0).sum
def check (u:Code) (b:Forms) (d:ℕ) (a c:BF64): Bool:=
 (List.range (d+1)).all fun i=>decide (dot u b i=(if i=0 then a else 0)+(if i=2 then c else 0))
theorem mix_eq (p:K[X][X]) (s:ℕ→BF64) (eq:∀i,p.coeff i=ψ (s i))
 (l:List BF64) (j i:ℕ):
 (leval (C.comp ψ) l (X^j)*p).coeff i=ψ (mix s l j i):=by
 induction l generalizing j with
 | nil =>simp[leval,mix]
 | cons a b ih =>
  rw[leval,add_mul,mul_assoc,RingHom.comp_apply,coeff_add,coeff_C_mul,←pow_mul,
   show j*2=j+j by omega,ih,coeff_X_pow_mul',mix]
  split_ifs with h
  ·rw[eq,lowMul_eq,map_add,map_mul]
  ·have bad (t:List BF64) (m:ℕ) (hi:i<m):mix s t m i=0:=by
    cases t<;>simp[mix,not_le.mpr hi]
   rw[bad _ _ (by omega),map_zero,mul_zero,add_zero]
theorem read_eq (b:Forms) (i:ℕ):(prod ψ b).coeff i=ψ (readC b i):=by
 induction b generalizing i with
 | nil=>simp [prod,readC,coeff_one,apply_ite]
 | cons a b ih =>
  simpa only[prod,linear,readC,pow_one] using mix_eq (prod ψ b) (readC b) ih a 1 i
def get (u:Code) (P:K[X][X]):K[X]:=(u.map fun v=>ψ v.2 * P.coeff v.1).sum
theorem get_add (u:Code) (P Q:K[X][X]):get u (P+Q)=get u P+get u Q:=by
 induction u with
 | nil=>simp[get]
 | cons a b ih=>simp only[get,List.map_cons,List.sum_cons,coeff_add,mul_add] at *;rw[ih];ring
theorem get_c (u:Code) (a:K[X]) (P:K[X][X]):get u (C a*P)=a*get u P:=by
 induction u with
 | nil=>simp[get]
 | cons v b ih=>simp only[get,List.map_cons,List.sum_cons,coeff_C_mul] at *;rw[ih];ring
theorem get_zero (u:Code):get u 0=0:=by simp[get]
theorem get_basis (u:Code) (b:Forms) (i:ℕ):get u (X^i*prod ψ b)=ψ (dot u b i):=by
 induction u with
 | nil=>simp[get,dot]
 | cons v l ih =>
  simp only [get,dot,List.map_cons,List.sum_cons] at *
  rw[ih,coeff_X_pow_mul',map_add]
  split<;>simp[read_eq,lowMul_eq]
def shiftP:K[X]→+*K[X][X]:=eval₂RingHom (C.comp C) (X+C X)
theorem shift_deg (p:K[X]):(shiftP p).natDegree≤p.natDegree:=by
 have e:shiftP p=(p.map (C:K→+*K[X])).comp (X+C X):=by
  simp[shiftP,comp,eval₂_map]
 rw[e,natDegree_comp,natDegree_X_add_C,mul_one]
 exact natDegree_map_le
theorem shift_const (p:K[X]):(shiftP p).coeff 0=p:=by
 rw[coeff_zero_eq_eval_zero]
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,eval_add,hp,hq]
 | monomial n a=>simp[←C_mul_X_pow_eq_monomial,shiftP]
theorem shift_lin (a:List BF64):shiftP (linear φ a)=linear ψ a+C (linear φ a):=by
 have step (x:K[X]):shiftP (leval ψ a x)=leval (C.comp ψ) a (shiftP x):=by
  induction a generalizing x with
  | nil=>simp[leval]
  | cons u v ih=>simp only[leval,map_add,map_mul,map_pow,ih,RingHom.comp_apply];simp[shiftP,ψ]
 change shiftP (leval ψ a X)=leval (C.comp ψ) a X+C (leval ψ a X)
 rw[step,show shiftP X=X+C X by simp[shiftP],ladd,←leval_map ψ C]
theorem get_sum (u:Code) (s:Finset ℕ) (f:ℕ→K[X][X]):
 get u (∑i∈s,f i)=∑i∈s,get u (f i):=by
 induction s using Finset.induction_on with
 | empty=>simp[get_zero]
 | insert a s e ih=>rw[Finset.sum_insert e,get_add,ih,Finset.sum_insert e]
theorem get_checked {u:Code} {b:Forms} {d:ℕ} {a c:BF64}
 (v:check u b d a c=true) (p:K[X]) (h:p.natDegree≤d) (lo:2≤d):
 get u (shiftP p*prod ψ b)=ψ a*p+ψ c*(shiftP p).coeff 2:=by
 have eq:=as_sum_range_C_mul_X_pow' (shiftP p) (n:=d+1) (by have:=shift_deg p;omega)
 conv_lhs=>rw[eq,Finset.sum_mul,get_sum]
 have base (i:ℕ) (hi:i∈Finset.range (d+1)):
    get u (C ((shiftP p).coeff i)*X^i*prod ψ b)=
     (if i=0 then ψ a*p else 0)+(if i=2 then ψ c*(shiftP p).coeff 2 else 0):=by
  rw[mul_assoc,get_c,get_basis]
  have ok:=of_decide_eq_true ((List.all_eq_true.mp v) i (List.mem_range.mpr (Finset.mem_range.mp hi)))
  rw[ok]
  split_ifs<;>subst_vars<;>simp only[map_add,map_zero,zero_add,add_zero,mul_zero,shift_const]<;>first|omega|ring
 rw[Finset.sum_congr rfl base,Finset.sum_add_distrib]
 simp [show 2<d+1 by omega]
def act (u:Code) (p:K[X]):K[X]:=get u (shiftP p)
theorem act_add (u:Code) (p q:K[X]):act u (p+q)=act u p+act u q:=by
 simp only [act,map_add,get_add]
theorem act_zero (u:Code):act u 0=0:=by simp[act,get_zero]
theorem act_pow (u:Code) (bd:∀v∈u,v.1<128) (p q:K[X]):
 act u (p*q^128)=act u p*q^128:=by
 obtain ⟨z,eq⟩:X∣shiftP q-C q:=X_dvd_iff.mpr (by simp[shift_const])
 have e:shiftP q=C q+X*z:=by rw[←eq];ring
 unfold act
 rw[map_mul,map_pow,e,show (128:ℕ)=2^7 by decide,add_pow_char_pow,mul_pow,←map_pow,mul_add,get_add,
   mul_comm _ (C _),get_c]
 have aux (r:K[X][X]):get u (X^128*r)=0:=by
  unfold get
  apply List.sum_eq_zero
  intro t ht
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ht
  simp[coeff_X_pow_mul',not_le.mpr (bd v hv)]
 rw[show shiftP p*(X^(2^7)*z^(2^7))=X^128*(shiftP p*z^128) by ring,aux,add_zero,mul_comm]
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
