import ProximityPrize.SubmissionBinaryLower.BinPack40
import ProximityPrize.SubmissionBinaryLower.BinPack10
import ProximityPrize.SubmissionBinaryLower.Root67
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {D P B:ℕ} {h l p:F[X]}
abbrev Ix:=Fin 3 × Fin 4
def shape (h l:F[X]) (a b:F) (i:Ix):F[X]:=
  C a^(2-i.1.val)*(C a*h-C b)^i.1.val*l^i.2.val
theorem smallLayer (f:Frame S P D h l p) (hd:h.natDegree=D)
 (bound:p.natDegree≤S.e.natDegree)
 (rank:∀a b:F,a≠0→Test P (shape h l a b)) (k r:ℕ)
 (cheap:2*S.e.natDegree+k≤B) (pos:0<r) (low:r≤P)
 (high:2*D+3*S.U.natDegree+k<(B+1)*r)
 (count:(2*S.e.natDegree+k+1)*r<12*(k+1)):Cut S B:=by
 by_contra no
 let c:=S.e.natDegree
 let v:=S.e^S.ℓ
 let t:=here S.e*C h-here p
 let W (i:Ix):F[X][X]:=here S.e^(2-i.1.val)*t^i.1.val*C (l^i.2.val)
 let T (i:Ix):F[X]:=h^i.1.val*(S.U^i.2.val*v^(3-i.2.val))
 have td:t.natDegree≤c:=by
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_mul_C_le _ _).trans (here_deg _)) ((here_deg p).trans bound)
 have ed:(here S.e).natDegree≤c:=here_deg _
 have sum2 (i:Ix):(2-i.1.val)*c+i.1.val*c=2*c:=by
  rw[←add_mul,Nat.sub_add_cancel (by omega)]
 apply via (c:=2*c) no W T (2*D+3*S.U.natDegree) 2 (3*S.ℓ) _ _ _ _ cheap pos
    (by rw[f.len];exact low) high (by simpa [Ix] using count)
 ·intro i
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw[natDegree_pow,natDegree_pow,←sum2 i]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ed) (Nat.mul_le_mul_left _ td)
 ·intro i
  have vd:v.natDegree≤S.U.natDegree:=by
   unfold v
   rw[natDegree_pow,f.len,f.top];omega
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_mul_le.trans ?_))
  ·rw[natDegree_pow,hd];exact Nat.mul_le_mul_right _ (by omega)
  rw[natDegree_pow,natDegree_pow]
  refine (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ vd)).trans ?_
  rw[←add_mul,Nat.add_sub_of_le (by omega)]
 ·intro R _ _ σ x y nil hj hu he i
  have ej:(S.e.eval₂ σ x)*((eval₂RingHom σ (x+y)) h)=see σ x y t:=by
   rw[f.ej,eval₂_add,eval₂_mul] at hj
   rw[coe_eval₂RingHom,f.high R σ x y]
   unfold t
   rw[map_sub,map_mul,see_here,see_eval,see_here]
   linear_combination hj
  obtain ⟨j,hj'⟩:=f.pow
  have np:=nil
  rw[f.len,hj'] at np
  have ev:(eval₂RingHom σ (x+y)) v=(S.e.eval₂ σ x)^S.ℓ:=by
   unfold v
   rw[map_pow,f.len,hj',coe_eval₂RingHom,step_pow σ x y j np]
  have eu:(eval₂RingHom σ (x+y)) S.U=(S.e.eval₂ σ x)^S.ℓ*l.eval₂ σ y:=by
   rw[f.eu,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.len,hj'] at hu
   rw[f.eu,map_add,map_mul,map_pow,map_pow,f.len,hj']
   simp only[coe_eval₂RingHom,step_pow σ x y j np,f.low R σ x y]
   linear_combination hu
  unfold T W
  rw[map_mul,map_pow,map_mul,map_pow,map_pow,ev,eu,map_mul,map_mul,map_pow,map_pow,
    see_here,see_eval,eval₂_pow,←ej]
  have te:(S.e.eval₂ σ x)^(2-i.1.val)*(S.e.eval₂ σ x)^i.1.val=(S.e.eval₂ σ x)^2:=by
   rw[←pow_add,Nat.sub_add_cancel (by omega)]
  have tu:((S.e.eval₂ σ x)^S.ℓ)^i.2.val*((S.e.eval₂ σ x)^S.ℓ)^(3-i.2.val)=(S.e.eval₂ σ x)^(3*S.ℓ):=by
   rw[←pow_add,Nat.add_sub_of_le (by omega),pow_mul']
  rw[mul_pow,mul_pow,←te,←tu]
  ring
 ·rw[f.len]
  have top:(fun i:Ix=>(W i).coeff (2*c))=shape h l (S.e.coeff c) (p.coeff c):=by
   funext i
   unfold W shape
   rw[coeff_mul_C,←sum2 i,coeff_mul_add_eq_of_natDegree_le
    (natDegree_pow_le_of_le _ ed) (natDegree_pow_le_of_le _ td),
    coeff_pow_of_natDegree_le ed,coeff_pow_of_natDegree_le td]
   simp[t,here,coeff_sub,coeff_mul_C,coeff_map]
  rw[top]
  exact rank _ _ (leadingCoeff_ne_zero.mpr f.en)
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def inv6 : List BF64:=[elt 5234313607304865334,elt 4682110348290962813,elt 12421885778444906359,
  elt 5198422475941132478,elt 1552875386710717153]
def alpha6 : List BF64:=[elt 7018698186103860356,elt 1003383547435114701,elt 13520085243339112958,
  elt 15663889868357789165,elt 17466465219561305688]
theorem uBct : (mix (low6.take 5) inv6).take 5 = [1,0,0,0,0] :=by decide +kernel
theorem uBcs : (mix (high6.take 5) inv6).take 5 = alpha6 :=by decide +kernel
variable {R:Type} [CommRing R] [CharP R 2]
theorem uApN (ι:BF64 →+* R) (xs:List BF64) : leval ι xs 0=0:=by
 induction xs with
 | nil=>rfl
 | cons c cs ih=>simp[leval,ih]
theorem uBPk (ι:BF64 →+* R) (xs:List BF64) (n:ℕ) (y:R) (nil:y^(2^n)=0):
 leval ι xs y=leval ι (xs.take n) y:=by
 induction n generalizing y xs with
 | zero=>simp only [pow_zero,pow_one] at nil;rw[nil,uApN,uApN]
 | succ n ih=>
   cases xs with
   | nil=>rfl
   | cons c cs=>
    rw[List.take_succ_cons,leval,leval,ih cs (y^2) (by rwa[←pow_mul,←pow_succ'])]
theorem nil72 (ι:BF64 →+* R) (xs:List BF64) (y:R) (nil:y^32=0):
 (leval ι xs y)^32=0:=by
 induction xs generalizing y with
 | nil=>simp[leval]
 | cons c cs ih=>
  rw[leval,show 32=2^5 by decide,add_pow_char_pow,show (2:ℕ)^5=32 by decide,mul_pow,nil,
    ih (y^2) (by rw[←pow_mul,mul_comm,pow_mul,nil,zero_pow (by decide)])]
  simp
theorem uArO (ι:BF64 →+* R) (y:R) (nil:y^32=0):
 leval ι low6 (leval ι inv6 y)=y ∧
 leval ι high6 (leval ι inv6 y)=leval ι alpha6 y:=by
 have step (s:List BF64):leval ι s (leval ι inv6 y)=leval ι ((mix (s.take 5) inv6).take 5) y:=by
  rw[uBPk ι s 5 _ (nil72 ι _ _ nil),←mix_val]
  exact uBPk _ _ _ _ nil
 rw[step,step high6,uBct,uBcs]
 simp [leval]
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem move72 (η:BF64 →+* F) (a b:F) (w:Ix→F)
 (dv:(Polynomial.X:F[X])^256∣∑i,C (w i)*shape (linear η high6) (linear η low6) a b i):
 (Polynomial.X:F[X])^32∣∑i,C (w i)*shape (linear η alpha6) Polynomial.X a b i:=by
 let I:=Ideal.span ({((Polynomial.X:F[X])^32)}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 let z:F →+* A:=q.comp C
 rw[← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 letI:CharP A 2:=charP_of_injective_ringHom z.injective 2
 let y:=q Polynomial.X
 let τ:=z.comp η
 let x:=leval τ inv6 y
 have ny:y^32=0:=by
  unfold y
  rw[←map_pow];exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have nx:x^256=0:=by
  rw[show 256=32*8 by decide,pow_mul,nil72 _ _ _ ny,zero_pow (by decide)]
 let ρ:=eval₂RingHom z x
 have lo:ρ (linear η low6)=q Polynomial.X:=by
  rw[show ρ (linear η low6)=(linear η low6).eval₂ z x from rfl,u0T]
  exact (uArO τ _ ny).1
 have hi:ρ (linear η high6)=q (linear η alpha6):=by
  have ph:eval₂RingHom z y=q:=by ext <;> simp[z,y]
  conv => rhs;rw[←ph]
  simp only[ρ,coe_eval₂RingHom,u0T]
  exact (uArO τ _ ny).2
 have cc (a:F):ρ (C a)=q (C a):=by simp[ρ,z]
 obtain ⟨g,hg⟩:=dv
 have s:=congrArg ρ hg
 rw[map_mul,map_pow,show ρ Polynomial.X=x by simp[ρ],nx,zero_mul] at s
 simpa only [shape,map_sum,map_mul,map_sub,map_pow,lo,hi,cc] using s
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem uCPe (η:BF64 →+* F) (xs:List BF64) (n:ℕ) (hn:n=3 ∨ n=4)
 (j t:Fin 4): (linear η xs).coeff (2^n+j.val-t.val)=
  if t=j then η (atIndex xs n) else 0:=by
 split
 ·subst t
  rw[Nat.add_sub_cancel,uek]
 by_contra ne
 obtain ⟨k,hk⟩:=usv η xs _ ne
 obtain h|h:=lt_or_ge k 5
 ·interval_cases k <;> rcases hn with rfl|rfl <;> simp at hk <;> omega
 ·have big:2^5≤(2:ℕ)^k:=Nat.pow_le_pow_right (by decide) h
  rcases hn with rfl|rfl <;> norm_num at hk big <;> omega
theorem row72 (η:BF64 →+* F) (xs:List BF64) (a b:F) (w:Ix→F) (n:ℕ) (hn:n=3 ∨ n=4)
 (j:Fin 4) (an:a≠0)
 (dv:(Polynomial.X:F[X])^32∣∑i,C (w i)*shape (linear η xs) Polynomial.X a b i):
 w (1,j)*η (atIndex xs n)+w (2,j)*η (atIndex (shift 1 xs) n)=0:=by
 let m:=2^n+j.val
 have z:=X_pow_dvd_iff.mp dv m (by unfold m;rcases hn with rfl|rfl <;> norm_num <;> omega)
 have big (t:Fin 4):t.val<m:=by unfold m;rcases hn with rfl|rfl <;> norm_num <;> omega
 let W (t:Fin 4):=(∑i:Fin 3,C (w (i,t))*shape (linear η xs) Polynomial.X a b (i,t))
 have one (t:Fin 4): (W t).coeff m=if t=j then
    a^2*(w (1,j)*η (atIndex xs n)+w (2,j)*η (atIndex (shift 1 xs) n)) else 0:=by
  have tt:m-t.val≠0:=by have:=big t;omega
  simp only[W,Fin.sum_univ_three,shape,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 from rfl,
   Nat.sub_zero,show 2-1=1 by decide,show 2-2=0 by decide,pow_zero,pow_one,mul_one,one_mul,
   sub_pow_char,mul_pow,←map_pow C,show (linear η xs)^2=linear η (shift 1 xs) from ujc η 1 xs,
   coeff_add,coeff_C_mul,coeff_mul_X_pow',if_pos (big t).le,coeff_sub,coeff_C,if_neg tt]
  simp only [m,uCPe η _ _ hn]
  split <;> subst_vars <;> ring
 rw[Fintype.sum_prod_type,Finset.sum_comm] at z
 change (∑t:Fin 4,W t).coeff m=0 at z
 rw[finsetSum_coeff] at z
 simp_rw[one] at z
 simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true] at z
 exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ an)
theorem rank72 (η:BF64 →+* F) (a b:F) (an:a≠0):
 Test 256 (shape (linear η high6) (linear η low6) a b):=by
 intro w dv
 have z:=move72 η a b w dv
 let c:=η (atIndex alpha6 3)
 let d:=η (atIndex alpha6 4)
 let e:=η (atIndex (shift 1 alpha6) 3)
 let f:=η (atIndex (shift 1 alpha6) 4)
 have de:c*f-d*e≠0:=by
  apply sub_ne_zero.mpr
  unfold c d e f
  rw[←map_mul,←map_mul]
  apply η.injective.ne
  decide +kernel
 have sol (j:Fin 4):w (1,j)=0 ∧ w (2,j)=0:=by
  have s:w (1,j)*c+w (2,j)*e=0:=row72 η _ a b w 3 (Or.inl rfl) j an z
  have t:w (1,j)*d+w (2,j)*f=0:=row72 η _ a b w 4 (Or.inr rfl) j an z
  constructor
  ·apply (mul_eq_zero.mp (show (c*f-d*e)*w (1,j)=0 by linear_combination f*s-e*t)).resolve_left de
  ·apply (mul_eq_zero.mp (show (c*f-d*e)*w (2,j)=0 by linear_combination c*t-d*s)).resolve_left de
 rintro ⟨i,j⟩
 fin_cases i
 ·have cj:=X_pow_dvd_iff.mp z j.val (by omega)
  have van1 (t:Fin 4):w (1,t)=0:=(sol t).1
  have van2 (t:Fin 4):w (2,t)=0:=(sol t).2
  rw[Fintype.sum_prod_type,Fin.sum_univ_three] at cj
  simp only [van1,van2,map_zero,zero_mul,Finset.sum_const_zero,add_zero,shape,Fin.val_zero,
    Nat.sub_zero,pow_zero,mul_one,←map_pow C,finsetSum_coeff,coeff_C_mul,coeff_X_pow] at cj
  simp only [Fin.val_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at cj
  exact (mul_eq_zero.mp cj).resolve_right (pow_ne_zero _ an)
 ·exact (sol j).1
 ·exact (sol j).2
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
end
end
