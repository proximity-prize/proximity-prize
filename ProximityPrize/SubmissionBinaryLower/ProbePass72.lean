import ProximityPrize.SubmissionBinaryLower.ProbeHasse72
import ProximityPrize.SubmissionBinaryLower.DropHasse72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw ufC
section
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {D P B:ℕ} {h l p:F[X]}
abbrev Ix9x79:=Fin 4×Fin 8
def shape9x79 (h l:F[X]) (a b:F) (i:Ix9x79):F[X]:=
 C a^(3-i.1.val)*(C a*h-C b)^i.1.val*l^i.2.val
theorem small9x79 (f:Frame S P D h l p) (hd:h.natDegree=D)
 (bound:p.natDegree<=S.e.natDegree)
 (rank:∀a b:F,a≠0->Test P (shape9x79 h l a b)) (k r:ℕ)
 (cheap:3*S.e.natDegree+k<=B) (pos:0<r) (low:r<=P)
 (high:3*D+7*S.U.natDegree+k<(B+1)*r)
 (count:(3*S.e.natDegree+k+1)*r<32*(k+1)):Cut S B:=by
 by_contra no
 let c:=S.e.natDegree
 let v:=S.e^S.ℓ
 let t:=here S.e*C h-here p
 let W (i:Ix9x79):F[X][X]:=here S.e^(3-i.1.val)*t^i.1.val*C (l^i.2.val)
 let T (i:Ix9x79):F[X]:=h^i.1.val*(S.U^i.2.val*v^(7-i.2.val))
 have td:t.natDegree<=c:=by
  apply(natDegree_sub_le _ _).trans
  exact max_le ((natDegree_mul_C_le _ _).trans (here_deg _)) ((here_deg p).trans bound)
 have ed:(here S.e).natDegree<=c:=here_deg _
 have sum3 (i:Ix9x79):(3-i.1.val)*c+i.1.val*c=3*c:=by
  rw[<-add_mul,Nat.sub_add_cancel (by omega)]
 apply via (c:=3*c) no W T (3*D+7*S.U.natDegree) 3 (7*S.ℓ) _ _ _ _ cheap pos
    (by rw[f.len];exact low) high (by simpa [Ix9x79] using count)
 ·intro i
  refine(natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw[natDegree_pow,natDegree_pow,<-sum3 i]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ed) (Nat.mul_le_mul_left _ td)
 ·intro i
  have vd:v.natDegree<=S.U.natDegree:=by
   unfold v
   rw[natDegree_pow,f.len,f.top];omega
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_mul_le.trans ?_))
  ·rw[natDegree_pow,hd];exact Nat.mul_le_mul_right _ (by omega)
  rw[natDegree_pow,natDegree_pow]
  refine(Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ vd)).trans ?_
  rw[<-add_mul,Nat.add_sub_of_le (by omega)]
 ·intro R _ _ σ x y nil hj hu he i
  have ej:(S.e.eval₂ σ x)*((eval₂RingHom σ (x+y)) h)=see σ x y t:=by
   rw[f.ej,eval₂_add,eval₂_mul] at hj
   rw[coe_eval₂RingHom,f.high R σ x y]
   unfold t
   rw[map_sub,map_mul,see_here,see_eval,see_here]
   linear_combination hj
  obtain⟨j,hj'⟩:=f.pow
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
    see_here,see_eval,eval₂_pow,<-ej]
  have te:(S.e.eval₂ σ x)^(3-i.1.val)*(S.e.eval₂ σ x)^i.1.val=(S.e.eval₂ σ x)^3:=by
   rw[<-pow_add,Nat.sub_add_cancel (by omega)]
  have tu:((S.e.eval₂ σ x)^S.ℓ)^i.2.val*((S.e.eval₂ σ x)^S.ℓ)^(7-i.2.val)=(S.e.eval₂ σ x)^(7*S.ℓ):=by
   rw[<-pow_add,Nat.add_sub_of_le (by omega),pow_mul']
  rw[mul_pow,mul_pow,<-te,<-tu]
  ring
 ·rw[f.len]
  have top:(fun i:Ix9x79=>(W i).coeff (3*c))=shape9x79 h l (S.e.coeff c) (p.coeff c):=by
   funext i
   unfold W shape9x79
   rw[coeff_mul_C,<-sum3 i,coeff_mul_add_eq_of_natDegree_le
    (natDegree_pow_le_of_le _ ed) (natDegree_pow_le_of_le _ td),
    coeff_pow_of_natDegree_le ed,coeff_pow_of_natDegree_le td]
   simp[t,here,coeff_sub,coeff_mul_C,coeff_map]
  rw[top]
  exact rank _ _ (leadingCoeff_ne_zero.mpr f.en)
theorem move9x79 (η:BF64 →+* F) (a b:F) (w:Ix9x79->F)
 (dv:(Polynomial.X:F[X])^256∣∑i,C (w i)*shape9x79 (linear η high6) (linear η low6) a b i):
 (Polynomial.X:F[X])^32∣∑i,C (w i)*shape9x79 (linear η alpha6) Polynomial.X a b i:=by
 let I:=Ideal.span ({((Polynomial.X:F[X])^32)}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 let z:F →+* A:=q.comp C
 rw[<- Ideal.mem_span_singleton,<- Ideal.Quotient.eq_zero_iff_mem]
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
  rw[<-map_pow];exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have nx:x^256=0:=by
  rw[show 256=32*8 by decide,pow_mul,nil72 _ _ _ ny,zero_pow (by decide)]
 let ρ:=eval₂RingHom z x
 have lo:ρ (linear η low6)=q Polynomial.X:=by
  rw[show ρ (linear η low6)=(linear η low6).eval₂ z x from rfl,u0T]
  exact(uArO τ _ ny).1
 have hi:ρ (linear η high6)=q (linear η alpha6):=by
  have ph:eval₂RingHom z y=q:=by ext<;>simp[z,y]
  conv=>rhs;rw[<-ph]
  simp only[ρ,coe_eval₂RingHom,u0T]
  exact(uArO τ _ ny).2
 have cc (a:F):ρ (C a)=q (C a):=by simp[ρ,z]
 obtain⟨g,hg⟩:=dv
 have s:=congrArg ρ hg
 rw[map_mul,map_pow,show ρ Polynomial.X=x by simp[ρ],nx,zero_mul] at s
 simpa only [shape9x79,map_sum,map_mul,map_sub,map_pow,lo,hi,cc] using s
theorem rowDown9x79 (W:Fin 8->F[X]) (dv:(Polynomial.X:F[X])^32∣∑i,W i*Polynomial.X^i.val)
 (m:ℕ) (low:8<=m) (high:m<=24)
 (off:∀t:Fin 8,∀n:ℕ,m<n+8->n<m+8->n≠m->(n<m->(W t).coeff m=0)->(W t).coeff n=0):
 ∀j:Fin 8,(W j).coeff m=0:=by
 have step (b:ℕ) (j:Fin 8) (lt:7<j.val+b):(W j).coeff m=0:=by
  induction b generalizing j with
  | zero=>omega
  | succ b ih=>
   have h:=X_pow_dvd_iff.mp dv (m+j.val) (by omega)
   rw[finsetSum_coeff,Finset.sum_eq_single j] at h
   ·rwa[coeff_mul_X_pow',if_pos (by omega),Nat.add_sub_cancel] at h
   ·intro i _ ne
    have d:=Fin.val_ne_of_ne ne
    rw[coeff_mul_X_pow',if_pos (by omega)]
    exact off i _ (by omega) (by omega) (by omega) (fun _=>ih i (by omega))
   ·simp
 exact fun j=>step 8 j (by omega)
theorem rowProd9x79 (p q:F[X])
 (ph:∀n:ℕ,8<n->n<32->n≠16->p.coeff n=0)
 (qh:∀n:ℕ,8<n->n<32->n≠16->q.coeff n=0)
 (n:ℕ) (na:24<=n) (nb:n<32):
 (p*q).coeff n=if n=24 then p.coeff 8*q.coeff 16+p.coeff 16*q.coeff 8 else 0:=by
 have vanish (i j:ℕ) (ij:i+j=n) (a:i≠8\/j≠16) (b:i≠16\/j≠8):
     p.coeff i*q.coeff j=0:=by
  by_cases h:8 < i/\i≠16
  ·rw[ph i h.1 (by omega) h.2,zero_mul]
  rw[qh j (by omega) (by omega) (by omega),mul_zero]
 rw[Polynomial.coeff_mul]
 split
 ·rename_i e
  let s:Finset (ℕ×ℕ):={(8,16),(16,8)}
  have sub:s⊆Finset.antidiagonal n:=by rw[e];unfold s;decide
  rw[<-Finset.sum_subset sub]
  ·simp[s]
  rintro⟨i,j⟩ mem ne
  have ij:i+j=n:=Finset.mem_antidiagonal.mp mem
  simp [s] at ne
  apply vanish _ _ ij<;>omega
 ·rename_i e
  apply Finset.sum_eq_zero
  rintro⟨i,j⟩ mem
  have ij:i+j=n:=Finset.mem_antidiagonal.mp mem
  apply vanish _ _ ij<;>omega
theorem rowRank9x79 (p:F[X]) (a:F) (an:a≠0)
 (ph:∀n:ℕ,8<n->n<32->n≠16->p.coeff n=0)
 (qh:∀n:ℕ,8<n->n<32->n≠16->(p^2).coeff n=0)
 (de:p.coeff 8*(p^2).coeff 16-p.coeff 16*(p^2).coeff 8≠0)
 (w:Ix9x79->F)
 (dv:(Polynomial.X:F[X])^32∣∑i,C (w i)*(C a^(3-i.1.val)*p^i.1.val*Polynomial.X^i.2.val)):
 ∀i,w i=0:=by
 let q:=p^2
 let W (t:Fin 8):F[X]:=C (w (0,t)*a^3)+C (w (1,t)*a^2)*p+C (w (2,t)*a)*q+C (w (3,t))*(p*q)
 have dvd:(Polynomial.X:F[X])^32∣∑t:Fin 8,W t*Polynomial.X^t.val:=by
  rw[Fintype.sum_prod_type,Finset.sum_comm] at dv
  convert dv using 1
  apply Finset.sum_congr rfl
  intro t _
  rw[Fin.sum_univ_four]
  simp only [W,q,Fin.val_zero,Fin.val_one,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,
    Nat.sub_zero,show 3-1=2 by decide,show 3-2=1 by decide,show 3-3=0 by decide,map_mul,map_pow]
  ring
 have co (t:Fin 8) (n:ℕ) (pos:n≠0):(W t).coeff n=
   w (1,t)*a^2*p.coeff n+w (2,t)*a*q.coeff n+w (3,t)*(p*q).coeff n:=by
  simp only [W,coeff_add,coeff_C_mul,coeff_C,if_neg pos,zero_add]
 have c24 (t:Fin 8):(W t).coeff 24=0->w (3,t)=0:=by
  rw[co t _ (by decide),ph 24 (by decide) (by decide) (by decide),show q.coeff 24=0 from qh 24 (by decide) (by decide) (by decide),
    rowProd9x79 p q ph qh 24 le_rfl (by decide),if_pos rfl,mul_zero,mul_zero,zero_add,zero_add]
  intro eq
  apply(mul_eq_zero.mp eq).resolve_right
  intro bad
  have zz:=CharTwo.add_self_eq_zero (p.coeff 16*q.coeff 8)
  apply de
  change p.coeff 8*q.coeff 16-p.coeff 16*q.coeff 8=0
  linear_combination bad-zz
 have v3 (t:Fin 8):w (3,t)=0:=by
  apply c24
  refine rowDown9x79 W dvd 24 (by decide) le_rfl ?_ t
  intro u n la lb ne prev
  rw[co u n (by omega),ph n (by omega) (by omega) (by omega),show q.coeff n=0 from qh n (by omega) (by omega) (by omega),mul_zero,mul_zero,zero_add,zero_add]
  by_cases h:n<24
  ·rw[c24 u (prev h),zero_mul]
  rw[rowProd9x79 p q ph qh n (by omega) (by omega),if_neg ne,mul_zero]
 have core (t:Fin 8) (n:ℕ) (pos:n≠0):(W t).coeff n=w (1,t)*a^2*p.coeff n+w (2,t)*a*q.coeff n:=by
  rw[co t _ pos,v3,zero_mul,add_zero]
 have v16:=rowDown9x79 W dvd 16 (by decide) (by decide) (by
  intro t n la lb ne _
  rw[core t _ (by omega),ph n (by omega) (by omega) ne,show q.coeff n=0 from qh n (by omega) (by omega) ne,mul_zero,mul_zero,zero_add])
 have sol (t:Fin 8) (eq:(W t).coeff 8=0):w (1,t)=0/\w (2,t)=0:=by
  have hi:=v16 t
  rw[core t 8 (by decide)] at eq
  rw[core t 16 (by decide)] at hi
  change p.coeff 8*q.coeff 16-p.coeff 16*q.coeff 8≠0 at de
  constructor
  ·apply(mul_eq_zero.mp (show w (1,t)*a^2=0 from (mul_eq_zero.mp (show
     (p.coeff 8*q.coeff 16-p.coeff 16*q.coeff 8)*(w (1,t)*a^2)=0 by
      linear_combination q.coeff 16*eq-q.coeff 8*hi)).resolve_left de)).resolve_right (pow_ne_zero _ an)
  ·apply(mul_eq_zero.mp (show w (2,t)*a=0 from (mul_eq_zero.mp (show
     (p.coeff 8*q.coeff 16-p.coeff 16*q.coeff 8)*(w (2,t)*a)=0 by
      linear_combination p.coeff 8*hi-p.coeff 16*eq)).resolve_left de)).resolve_right an
 have v8:=rowDown9x79 W dvd 8 le_rfl (by decide) (by
  intro t n la lb ne prev
  rw[core t _ (by omega)]
  by_cases h:n<8
  ·obtain⟨a1,a2⟩:=sol t (prev h)
   rw[a1,a2,zero_mul,zero_mul,zero_mul,zero_mul,add_zero]
  rw[ph n (by omega) (by omega) (by omega),show q.coeff n=0 from qh n (by omega) (by omega) (by omega),mul_zero,mul_zero,add_zero])
 have v1 (t:Fin 8):w (1,t)=0:=(sol t (v8 t)).1
 have v2 (t:Fin 8):w (2,t)=0:=(sol t (v8 t)).2
 rintro⟨i,j⟩
 fin_cases i
 ·have cj:=X_pow_dvd_iff.mp dvd j.val (by omega)
  simp only [W,v1,v2,v3,zero_mul,map_zero,add_zero,finsetSum_coeff,coeff_C_mul,coeff_X_pow] at cj
  simp only [Fin.val_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at cj
  exact(mul_eq_zero.mp cj).resolve_right (pow_ne_zero _ an)
 ·exact v1 j
 ·exact v2 j
 ·exact v3 j
theorem rowSparse9x79 (η:BF64 →+* F) (xs:List BF64) (n:ℕ)
 (low:8<n) (high:n<32) (ne:n≠16):(linear η xs).coeff n=0:=by
 by_contra nz
 obtain⟨k,hk⟩:=usv η xs n nz
 obtain h|h:=lt_or_ge k 5
 ·interval_cases k<;>norm_num at hk<;>omega
 have big:2^5<=(2:ℕ)^k:=Nat.pow_le_pow_right (by decide) h
 norm_num at big
 omega
theorem rank9x79 (η:BF64 →+* F) (a b:F) (an:a≠0):
 Test 256 (shape9x79 (linear η high6) (linear η low6) a b):=by
 intro w dv
 have z:=move9x79 η a b w dv
 let p:=C a*linear η alpha6-C b
 have sq:p^2=C (a^2)*linear η (shift 1 alpha6)-C (b^2):=by
  unfold p
  rw[sub_pow_char,mul_pow,<-map_pow,<-map_pow,show (linear η alpha6)^2=linear η (shift 1 alpha6) from ujc η 1 alpha6]
 refine rowRank9x79 p a an ?_ ?_ ?_ w z
 ·intro n low high ne
  unfold p
  rw[coeff_sub,coeff_C_mul,rowSparse9x79 η _ n low high ne,coeff_C,if_neg (by omega),mul_zero,sub_zero]
 ·intro n low high ne
  rw[sq,coeff_sub,coeff_C_mul,rowSparse9x79 η _ n low high ne,coeff_C,if_neg (by omega),mul_zero,sub_zero]
 ·let c:=η (atIndex alpha6 3)
  let d:=η (atIndex alpha6 4)
  let e:=η (atIndex (shift 1 alpha6) 3)
  let f:=η (atIndex (shift 1 alpha6) 4)
  have de:c*f-d*e≠0:=by
   apply sub_ne_zero.mpr
   unfold c d e f
   rw[<-map_mul,<-map_mul]
   apply η.injective.ne
   decide +kernel
  rw[sq]
  unfold p
  simp only[coeff_sub,coeff_C_mul,coeff_C,if_neg (by decide:(8:ℕ)≠0),if_neg (by decide:(16:ℕ)≠0),sub_zero]
  simp only [show (8:ℕ)=2^3 by decide,show (16:ℕ)=2^4 by decide,uek]
  convert mul_ne_zero (pow_ne_zero 3 an) de using 1
  unfold c d e f
  ring
end
end
section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem wideStep9x79 {d U:ℕ} (u:Axis S 0 256 0 d 8192) (v:Axis S 1 256 76 d U)
 (pad:Offers S 1 0 44 0) (n k b M:ℕ) (kp:0<k) (cap:k+b<=1024) (budget:b<=n*32)
 (gap:∀t:Fin (n+1),0<t.val->k+b<=t.val*U%8192/\t.val*U%8192+k<=8192)
 (un:U<=8192) (rl:256<=S.ℓ) (high:84*(d+8192)+1023<(M+1)*256)
 (count:(n*76+k)*256<(∑ l:Fin (n+1),(85-l.val)*(if l.val=0 then k+b else k))):Cut S M:=by
 let W (l:Fin (n+1)):=if l.val=0 then k+b else k
 let I:=Σ l:Fin (n+1),Fin (85-l.val)×Fin (W l)
 let T (z:I):=84*d+(z.2.1.val*8192+z.1.val*U+z.2.2.val)
 have supply (z:I):Offers S n (84*256) (n*76+k-1) (T z):=by
  obtain⟨l,i,x⟩:=z
  have hi:=i.isLt
  have hx:=x.isLt
  unfold W at hx
  have h₁:=u.mix (84-l.val) ⟨i.val,by omega⟩
  have h₂:=v.2.pow l.val
  have h₃:=pad.pow (n-l.val)
  have h:=(((h₁.mul h₂).mul h₃).shift x.val)
  have hl:l.val<=84:=by omega
  have e:(84-l.val)*d+l.val*d=84*d:=by rw[<-Nat.add_mul,Nat.sub_add_cancel hl]
  simp only [mul_zero,mul_one,zero_add,add_zero,mul_add] at h
  dsimp only [T]
  convert h.raise (c':=n*76+k-1) (by split at hx<;>omega) using 1<;>omega
 have wide (l:Fin (n+1)) (x:Fin (W l)):x.val<k+b:=by
  have h:=x.isLt
  unfold W at h
  split at h<;>omega
 have sep (l l':Fin (n+1)) (i i':ℕ) (x:Fin (W l)) (x':Fin (W l')) (lt:l.val<l'.val)
   (eq:i*8192+l.val*U+x.val=i'*8192+l'.val*U+x'.val):False:=by
  have hx:=wide l x
  have hx':x'.val<k:=by
   have e:W l'=k:=by unfold W;exact if_neg (by omega)
   exact lt_of_lt_of_eq x'.isLt e
  let t:Fin (n+1):=⟨l'.val-l.val,by omega⟩
  obtain⟨lo,hi⟩:=gap t (by dsimp [t];omega)
  have de:t.val*U+l.val*U=l'.val*U:=by rw[<-Nat.add_mul];congr 1;dsimp [t];omega
  have h:=Nat.mod_add_div (t.val*U) 8192
  omega
 apply schedule T supply 256 M (by decide) rl
 ·rintro⟨l,i,x⟩ ⟨l',i',x'⟩ eq
  dsimp only [T] at eq
  replace eq:=Nat.add_left_cancel eq
  have hl:l=l':=by
   apply Fin.ext
   rcases lt_trichotomy l.val l'.val with lt|et|gt
   ·exact(sep l l' _ _ x x' lt eq).elim
   ·exact et
   ·exact(sep l' l _ _ x' x gt eq.symm).elim
  subst l'
  have hx:=wide l x
  have hx':=wide l x'
  have ii:i.val=i'.val:=by omega
  have ex:x.val=x'.val:=by omega
  rw[Fin.ext ii,Fin.ext ex]
 ·rintro⟨l,i,x⟩
  dsimp only [T]
  have hx:=wide l x
  have h:=Nat.mul_le_mul_left l.val un
  omega
 ·rw [Nat.sub_add_cancel (by omega:1<=n*76+k)]
  simp only [I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact count
theorem wideCut9x79 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+32) (cc:p.natDegree<=76)
 (tail:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Cut S ((84*S.U.natDegree+1023)/256):=by
 obtain⟨_,u⟩:=axes72 f hd 32 76 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:Axis S 1 256 76 (256*S.e.natDegree) (256*r):=
   uArP (b:=0) f hd sp ld (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 have pad:Offers S 1 0 44 0:=by
  refine⟨1,one_ne_zero,natDegree_one,here S.e,(here_deg S.e).trans (by omega),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 by_cases rare:r=21\/r=31
 ·exact wideStep9x79 u v pad 15 256 480 _ (by decide) (by decide) (by decide)
   (by rcases rare with rfl|rfl<;>decide +kernel) (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 by_cases eight:r=24
 ·exact wideStep9x79 u v pad 3 1024 0 _ (by decide) (by decide) (by decide)
   (by rw[eight];decide +kernel) (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 have gaps:∀q:Fin 32,17<=q.val->q.val≠21->q.val≠24->q.val≠31->
   ∀t:Fin (4+1),0<t.val->512+0<=t.val*(256*q.val)%8192/\t.val*(256*q.val)%8192+512<=8192:=by decide +kernel
 exact wideStep9x79 u v pad 4 512 0 _ (by decide) (by decide) (by decide)
   (gaps ⟨r,by omega⟩ (by dsimp;omega) (by dsimp;omega) eight (by dsimp;omega))
   (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
theorem uAqA64x9 {s b:ℕ} {a:F} (f:Frame S 256 8192 h l p)
 (sp:Sparse h) (hz:h.coeff 0=0) (pow:s=64)
 (pos:1<=b) (lo:(p+C a*(Polynomial.X^s*S.e)).natDegree<=S.e.natDegree+b)
 (i:ℕ):(hasseD i S.J S.e).natDegree<=2*S.e.natDegree+b:=by
 let m:=h+C a*Polynomial.X^s
 let q:=p+C a*(Polynomial.X^s*S.e)
 have sm:Sparse m:=by
  apply sp.add
  intro n _ nz
  by_cases g:n=s
  ·rw[g,pow];exact⟨6,rfl⟩
  simp[coeff_C_mul,coeff_X_pow,g] at nz
 have mz:m.coeff 0=0:=by
  rw[show m=h+_ from rfl,coeff_add,coeff_C_mul,coeff_X_pow,if_neg (by omega),hz,mul_zero,add_zero]
 have eq:S.J=m*S.e+q:=by
  unfold m q
  rw[f.ej]
  linear_combination -CharTwo.add_self_eq_zero (C a*(Polynomial.X^s*S.e))
 by_cases v:S.e.natDegree<=q.natDegree
 ·have hh:=uBDe sm mz eq v i
  change q.natDegree<=S.e.natDegree+b at lo
  omega
 let M:=m+Polynomial.X
 let Q:=q+Polynomial.X*S.e
 have qd:Q.natDegree=1+S.e.natDegree:=by
  have v1:(Polynomial.X*S.e).natDegree=1+S.e.natDegree:=by rw[natDegree_mul X_ne_zero f.en,natDegree_X]
  unfold Q
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega),v1]
 have MM:Sparse M:=sm.add (u1C (by rw[natDegree_X];decide))
 have MZ:M.coeff 0=0:=by simp[M,coeff_add,mz]
 have eq':S.J=M*S.e+Q:=by
  unfold M Q
  rw[eq]
  linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*S.e)
 have hh:=uBDe MM MZ eq' (by omega) i
 omega
theorem sqAxis9x79 {a:F} {r:ℕ} (f:Frame S 256 8192 h l p)
 (hd:h.natDegree=8192) (sp:Sparse h) (ld:l.natDegree=128)
 (cc:max S.e.natDegree p.natDegree<=72)
 (tail:(p+C a*(Polynomial.X^64*S.e)).natDegree=S.e.natDegree+r)
 (large:48<r):Axis S 2 256 144 (256*S.e.natDegree) (256*r):=by
 let v:=S.e^256
 let q:=p+C a*(Polynomial.X^64*S.e)
 obtain⟨z,dz⟩:=uDyn hd sp (a^128)
 have dz2:(C (z^2)*h^2+C (a^256)*Polynomial.X^16384).natDegree<=8192:=by
  have eq:(C z*h+C (a^128)*Polynomial.X^8192)^2=C (z^2)*h^2+C (a^256)*Polynomial.X^16384:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow,<-map_pow,<-map_pow,<-pow_mul,<-pow_mul]
  rw[<-eq,natDegree_pow]
  omega
 let g:=C (z^2)*(h^2*v)+S.U
 have xp:(C a*(Polynomial.X^64*S.e))^256=C (a^256)*Polynomial.X^16384*v:=by
  unfold v
  rw[mul_pow,mul_pow,map_pow,<-pow_mul,mul_assoc]
 have qp:q^256=p^256+C (a^256)*Polynomial.X^16384*v:=by
  rw[<-xp,show 256=2^8 by decide]
  exact add_pow_char_pow _ _ 2 _
 have up:S.U=l*v+p^256:=by rw[f.eu,f.len]
 have gg:g=(C (z^2)*h^2+C (a^256)*Polynomial.X^16384+l)*v+q^256:=by
  unfold g
  rw[up,qp,add_mul,add_mul]
  have zz:=CharTwo.add_self_eq_zero (C (a^256)*Polynomial.X^16384*v)
  linear_combination -zz
 have gd:g.natDegree=256*S.e.natDegree+256*r:=by
  rw[gg,natDegree_add_eq_right_of_natDegree_lt]
  ·rw[natDegree_pow,show q.natDegree=S.e.natDegree+r from tail,mul_add]
  apply lt_of_le_of_lt (natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_add_le _ _).trans (max_le dz2 (show l.natDegree<=8192 by omega))) le_rfl))
  unfold v
  rw[natDegree_pow,natDegree_pow,show q.natDegree=S.e.natDegree+r from tail,mul_add]
  omega
 obtain⟨p1,ph⟩:=f.u4e hd (by decide) 72 cc
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 rw[f.len] at pu pv
 have p2:=p1.pow 2
 rw[one_pow] at p2
 have w0:Packed S 2 256 144 v:=by simpa only [one_mul] using p2.mul pv
 have w1:Packed S 2 256 144 g:=by
  apply Packed.add
  ·apply Packed.scale
   exact(ph.pow 2).mul pv
  simpa only [one_mul] using p2.mul pu
 exact⟨⟨_,pow_ne_zero 256 f.en,by rw[natDegree_pow],w0⟩,
   ⟨g,by intro n;rw[n,natDegree_zero] at gd;omega,gd,w1⟩⟩
theorem sqStep9x79 {d U:ℕ} (u:Axis S 0 256 0 d 16384) (v:Axis S 2 256 144 d U) (w:Axis S 1 0 72 0 8192)
 (pad:Offers S 2 0 16 0) (n k b M:ℕ) (kp:0<k) (cap:k+b<=1792) (budget:b<=n*128)
 (gap:∀t:Fin (n+1),0<t.val->k+b<=t.val*U%8192/\t.val*U%8192+k<=8192)
 (un:U<=16384) (rl:256<=S.ℓ) (high:72*(d+16384)+8192+1791<(M+1)*256)
 (count:(n*144+72+k)*256<(∑ l:Fin (n+1),(73-l.val)*(2*(if l.val=0 then k+b else k)))):Cut S M:=by
 let W (l:Fin (n+1)):=if l.val=0 then k+b else k
 let I:=Σ l:Fin (n+1),Fin (73-l.val)×Fin 2×Fin (W l)
 let T (z:I):=72*d+((z.2.1.val*2+z.2.2.1.val)*8192+z.1.val*U+z.2.2.2.val)
 have supply (z:I):Offers S (2*n+1) (72*256) (n*144+72+k-1) (T z):=by
  obtain⟨l,i,j,x⟩:=z
  have hi:=i.isLt
  have hx:=x.isLt
  unfold W at hx
  have h₁:=u.mix (72-l.val) ⟨i.val,by omega⟩
  have h₂:=v.2.pow l.val
  have h₃:=pad.pow (n-l.val)
  have h:=((((h₁.mul h₂).mul h₃).mul (w.mix 1 j)).shift x.val)
  have hl:l.val<=72:=by omega
  have e:(72-l.val)*d+l.val*d=72*d:=by rw[<-Nat.add_mul,Nat.sub_add_cancel hl]
  simp only [mul_zero,mul_one,zero_add,add_zero,mul_add] at h
  dsimp only [T]
  convert h.raise (c':=n*144+72+k-1) (by split at hx<;>omega) using 1<;>omega
 have wide (l:Fin (n+1)) (x:Fin (W l)):x.val<k+b:=by
  have h:=x.isLt
  unfold W at h
  split at h<;>omega
 have sep (l l':Fin (n+1)) (i i':ℕ) (x:Fin (W l)) (x':Fin (W l')) (lt:l.val<l'.val)
   (eq:i*8192+l.val*U+x.val=i'*8192+l'.val*U+x'.val):False:=by
  have hx:=wide l x
  have hx':x'.val<k:=by
   have e:W l'=k:=by unfold W;exact if_neg (by omega)
   exact lt_of_lt_of_eq x'.isLt e
  let t:Fin (n+1):=⟨l'.val-l.val,by omega⟩
  obtain⟨lo,hi⟩:=gap t (by dsimp [t];omega)
  have de:t.val*U+l.val*U=l'.val*U:=by rw[<-Nat.add_mul];congr 1;dsimp [t];omega
  have h:=Nat.mod_add_div (t.val*U) 8192
  omega
 apply schedule T supply 256 M (by decide) rl
 ·rintro⟨l,i,j,x⟩ ⟨l',i',j',x'⟩ eq
  dsimp only [T] at eq
  replace eq:=Nat.add_left_cancel eq
  have hl:l=l':=by
   apply Fin.ext
   rcases lt_trichotomy l.val l'.val with lt|et|gt
   ·exact(sep l l' _ _ x x' lt eq).elim
   ·exact et
   ·exact(sep l' l _ _ x' x gt eq.symm).elim
  subst l'
  have hx:=wide l x
  have hx':=wide l x'
  have code:i.val*2+j.val=i'.val*2+j'.val:=by omega
  have ii:i.val=i'.val:=by omega
  have jj:j.val=j'.val:=by omega
  have ex:x.val=x'.val:=by omega
  rw[Fin.ext ii,Fin.ext jj,Fin.ext ex]
 ·rintro⟨l,i,j,x⟩
  dsimp only [T]
  have hx:=wide l x
  have h:=Nat.mul_le_mul_left l.val un
  omega
 ·rw [Nat.sub_add_cancel (by omega:1<=n*144+72+k)]
  simp only [I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact count
theorem sqCut9x79 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+64) (cc:p.natDegree<=72)
 (tail:(p+C a*(Polynomial.X^64*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+48<(p+C a*(Polynomial.X^64*S.e)).natDegree):
 Cut S (S.U.natDegree/3):=by
 obtain⟨w,u⟩:=axes72 f hd 64 72 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^64*S.e)).natDegree by omega)
 have v:Axis S 2 256 144 (256*S.e.natDegree) (256*r):=
   sqAxis9x79 f hd sp ld (by omega) hr (by omega)
 have pad1:Offers S 1 0 8 0:=by
  refine⟨1,one_ne_zero,natDegree_one,here S.e,(here_deg S.e).trans (by omega),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have pad:Offers S 2 0 16 0:=pad1.pow 2
 by_cases rare:r=53\/r=63
 ·exact sqStep9x79 u v w pad 12 256 1536 _ (by decide) (by decide) (by decide)
   (by rcases rare with rfl|rfl<;>decide +kernel) (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 by_cases eight:r=56
 ·exact sqStep9x79 u v w pad 3 1024 0 _ (by decide) (by decide) (by decide)
   (by rw[eight];decide +kernel) (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 have gaps:∀q:Fin 64,49<=q.val->q.val≠53->q.val≠56->q.val≠63->
   ∀t:Fin (4+1),0<t.val->512+0<=t.val*(256*q.val)%8192/\t.val*(256*q.val)%8192+512<=8192:=by decide +kernel
 exact sqStep9x79 u v w pad 4 512 0 _ (by decide) (by decide) (by decide)
   (gaps ⟨r,by omega⟩ (by dsimp;omega) (by dsimp;omega) eight (by dsimp;omega))
   (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
theorem hiStep9x79 {d D:ℕ} (u:Axis S 0 256 0 d D)
 (v:Axis S 1 0 72 0 8192) (pad:Offers S 1 0 39 0)
 (m n k b r M:ℕ) (kp:0<k) (cap:k+b<=D) (budget:b<=n*33)
 (gap:∀t:Fin (n+1),0<t.val->k+b<=t.val*8192%D/\t.val*8192%D+k<=D)
 (pos:0<r) (rl:r<=S.ℓ) (high:m*(d+D)+n*8192+(k+b-1)<(M+1)*r)
 (count:(n*72+k)*r<(∑ l:Fin (n+1),(m+1)*(if l.val=0 then k+b else k))):Cut S M:=by
 let W (l:Fin (n+1)):=if l.val=0 then k+b else k
 let I:=Σ l:Fin (n+1),Fin (m+1)×Fin (W l)
 let T (z:I):=m*d+(z.2.1.val*D+z.1.val*8192+z.2.2.val)
 have supply (z:I):Offers S n (m*256) (n*72+k-1) (T z):=by
  obtain⟨l,i,x⟩:=z
  have hx:=x.isLt
  unfold W at hx
  have h:=((((u.mix m i).mul (v.2.pow l.val)).mul (pad.pow (n-l.val))).shift x.val)
  simp only [mul_zero,mul_one,zero_add,add_zero] at h
  dsimp only [T]
  convert h.raise (c':=n*72+k-1) (by split at hx<;>omega) using 1<;>omega
 have wide (l:Fin (n+1)) (x:Fin (W l)):x.val<k+b:=by
  have h:=x.isLt
  unfold W at h
  split at h<;>omega
 have sep (l l':Fin (n+1)) (i i':ℕ) (x:Fin (W l)) (x':Fin (W l')) (lt:l.val<l'.val)
   (eq:i*D+l.val*8192+x.val=i'*D+l'.val*8192+x'.val):False:=by
  have hx:=wide l x
  have hx':x'.val<k:=by
   have e:W l'=k:=by unfold W;exact if_neg (by omega)
   exact lt_of_lt_of_eq x'.isLt e
  let t:Fin (n+1):=⟨l'.val-l.val,by omega⟩
  obtain⟨lo,hi⟩:=gap t (by dsimp [t];omega)
  have eq':i*D+x.val=i'*D+(t.val*8192+x'.val):=by dsimp [t];omega
  have mo:=congrArg (fun a:ℕ=>a%D) eq'
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (hx.trans_le cap),Nat.add_mod,
    Nat.mod_eq_of_lt (by omega:x'.val<D),
    Nat.mod_eq_of_lt (by omega:t.val*8192%D+x'.val<D)] at mo
  omega
 apply schedule T supply r M pos rl
 ·rintro⟨l,i,x⟩ ⟨l',i',x'⟩ eq
  dsimp only [T] at eq
  replace eq:=Nat.add_left_cancel eq
  have hl:l=l':=by
   apply Fin.ext
   rcases lt_trichotomy l.val l'.val with lt|et|gt
   ·exact(sep l l' _ _ x x' lt eq).elim
   ·exact et
   ·exact(sep l' l _ _ x' x gt eq.symm).elim
  subst l'
  have hx:=(wide l x).trans_le cap
  have hx':=(wide l x').trans_le cap
  have eq':i.val*D+x.val=i'.val*D+x'.val:=by omega
  have ex:=congrArg (fun a:ℕ=>a%D) eq'
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hx'] at ex
  rw[ex] at eq'
  have ii:=Nat.eq_of_mul_eq_mul_right (show 0<D by omega) (Nat.add_right_cancel eq')
  rw[Fin.ext ii,Fin.ext ex]
 ·rintro⟨l,i,x⟩
  dsimp only [T]
  have hx:=wide l x
  have h:=Nat.mul_le_mul_right D (show i.val<=m by omega)
  rw[Nat.mul_add] at high
  omega
 ·rw [Nat.sub_add_cancel (by omega:1<=n*72+k)]
  simp only [I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact count
theorem shiftOnce9x79 {J e m p:F[X]} (sm:Sparse m) (mz:m.coeff 0=0) (eq:J=m*e+p)
 (s j:ℕ) (sj:s=2^j) (a:F):
 Sparse (m+C a*Polynomial.X^s)/\(m+C a*Polynomial.X^s).coeff 0=0 /\
 J=(m+C a*Polynomial.X^s)*e+(p+C a*(Polynomial.X^s*e)):=by
 have sn:s≠0:=by rw[sj];exact pow_ne_zero _ (by decide)
 refine⟨?_,?_,?_⟩
 ·apply sm.add
  intro n _ nz
  by_cases g:n=s
  ·exact⟨j,g.trans sj⟩
  simp[coeff_C_mul,coeff_X_pow,g] at nz
 ·rw[coeff_add,coeff_C_mul,coeff_X_pow,if_neg (Ne.symm sn),mz,mul_zero,add_zero]
 ·rw[eq]
  linear_combination -CharTwo.add_self_eq_zero (C a*(Polynomial.X^s*e))
theorem drop15x9x79 {J e m q:F[X]} (en:e≠0) (sm:Sparse m) (mz:m.coeff 0=0)
 (eq:J=m*e+q) (lo:q.natDegree<=e.natDegree+15) (i:ℕ):
 (hasseD i J e).natDegree<=2*e.natDegree+14:=by
 by_cases v:e.natDegree<=q.natDegree
 ·by_cases d:q.natDegree<=e.natDegree+14
  ·have hh:=uBDe sm mz eq v i
   omega
  have lin:∀n:ℕ,(m^4).coeff n≠0->∃j,n=2^j:=by
   intro n nz
   by_cases nn:n=0
   ·subst n
    obtain⟨u,hu,h⟩:=uiL m 2 0 nz
    rw[show u=0 by norm_num at hu;omega,mz] at h
    contradiction
   exact(sm.twist 2) n (by omega) nz
  have le:2*2^0+4*(2^0*e.natDegree)<=(q^4).natDegree:=by rw[natDegree_pow];omega
  have pow:J^4=m^4*e^4+q^4:=by
   rw[eq,show 4=2^2 by decide,add_pow_char_pow _ _ 2,mul_pow]
  have h:=uCNV _ J e _ 0 i (2*2^0) (by decide) lin pow le
  rw[natDegree_pow] at h
  omega
 let M:=m+Polynomial.X
 let Q:=q+Polynomial.X*e
 have qd:Q.natDegree=1+e.natDegree:=by
  have v1:(Polynomial.X*e).natDegree=1+e.natDegree:=by rw[natDegree_mul X_ne_zero en,natDegree_X]
  unfold Q
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega),v1]
 have MM:Sparse M:=sm.add (u1C (by rw[natDegree_X];decide))
 have MZ:M.coeff 0=0:=by simp[M,coeff_add,mz]
 have eq':J=M*e+Q:=by
  unfold M Q
  rw[eq]
  linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*e)
 have hh:=uBDe MM MZ eq' (by omega) i
 omega
theorem cash4608x9x79 {a:F} (f:Frame S 256 8192 h l p) (sp:Sparse h) (hz:h.coeff 0=0)
 (lo:(p+C a*(Polynomial.X^32*S.e)).natDegree<=S.e.natDegree+16)
 (i:ℕ):(hasseD i S.J S.e).natDegree<=2*S.e.natDegree+14:=by
 obtain⟨ms,mz,eq⟩:=shiftOnce9x79 sp hz f.ej 32 5 rfl a
 obtain lt|et:=lt_or_eq_of_le lo
 ·exact drop15x9x79 f.en ms mz eq (by omega) i
 obtain⟨b,t⟩:=trim72 f.en et (by decide)
 obtain⟨ns,nz,eq'⟩:=shiftOnce9x79 ms mz eq 16 4 rfl b
 exact drop15x9x79 f.en ns nz eq' (by omega) i
theorem stepTriangle78 {d U:ℕ} (u:Axis S 0 256 0 d 8192) (v:Axis S 1 256 70 d U)
 (pad:Offers S 1 0 70 0)
 (n k M j q:ℕ) (t:8192=2^j*(k+1)) (t':U=q*(k+1)) (odd:Odd q) (small:n<2^j)
 (un:U<=8192) (rl:256<=S.ℓ) (high:88*(d+8192)+k<(M+1)*256)
 (count:(n*70+k+1)*256<(∑ l:Fin (n+1),(89-l.val)*(k+1))):Cut S M:=by
 let I:=Σ l:Fin (n+1),Fin (89-l.val)×Fin (k+1)
 let T (z:I):=88*d+(z.2.1.val*8192+z.1.val*U+z.2.2.val)
 have supply (z:I):Offers S n (88*256) (n*70+k) (T z):=by
  obtain⟨l,i,x⟩:=z
  have h₁:=u.mix (88-l.val) ⟨i.val,by omega⟩
  have h₂:=v.2.pow l.val
  have h₃:=pad.pow (n-l.val)
  have h:=(((h₁.mul h₂).mul h₃).shift x.val)
  have hl:l.val<=88:=by have hi:=i.isLt;omega
  have e:(88-l.val)*d+l.val*d=88*d:=by rw[<-Nat.add_mul,Nat.sub_add_cancel hl]
  simp only [mul_zero,mul_one,zero_add,add_zero,mul_add] at h
  dsimp only [T]
  convert h.raise (c':=n*70+k) (by omega) using 1<;>omega
 apply schedule T supply 256 M (by decide) rl
 ·rintro⟨l,i,x⟩ ⟨l',i',x'⟩ eq
  dsimp only [T] at eq
  replace eq:=Nat.add_left_cancel eq
  rw[t,t',<-mul_assoc,<-mul_assoc,<-mul_assoc,<-mul_assoc,<-add_mul,<-add_mul] at eq
  have ex:=congrArg (fun b:ℕ=>b%(k+1)) eq
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at ex
  rw[ex] at eq
  replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<k+1 by omega) (Nat.add_right_cancel eq)
  have code:l.val*q ≡ l'.val*q [MOD 2^j]:=by
   have e:=congrArg (fun b:ℕ=>b%(2^j)) eq
   rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at e
   exact e
  have ll:=Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
    ((Nat.coprime_two_left.mpr odd).pow_left j) code) (by omega) (by omega)
  have he:l=l':=Fin.ext ll
  subst l'
  have ii:=Nat.eq_of_mul_eq_mul_right (by positivity:0<2^j) (Nat.add_right_cancel eq)
  rw[Fin.ext ii,Fin.ext ex]
 ·rintro⟨l,i,x⟩
  dsimp only [T]
  have h:=Nat.mul_le_mul_left l.val un
  omega
 ·simp only [I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact count
theorem pr32Tri78 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+32) (cc:p.natDegree<=70)
 (tail:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Cut S ((88*S.U.natDegree+2047)/256):=by
 obtain⟨_,u⟩:=axes72 f hd 32 70 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:Axis S 1 256 70 (256*S.e.natDegree) (256*r):=
   uArP (b:=0) f hd sp ld (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 obtain⟨p1,_⟩:=f.u4e hd (by decide) 70 (by omega)
 have pad:Offers S 1 0 70 0:=⟨1,one_ne_zero,natDegree_one,p1⟩
 by_cases g:¬2∣r
 ·exact stepTriangle78 u v pad 18 255 _ 5 r rfl (by omega) (by use r/2;omega) (by decide)
    (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 by_cases g':¬4∣r
 ·exact stepTriangle78 u v pad 6 511 _ 4 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 by_cases g'':¬8∣r
 ·exact stepTriangle78 u v pad 3 1023 _ 3 (r/4) rfl (by omega) (by use r/8;omega) (by decide)
    (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 exact stepTriangle78 u v pad 3 2047 _ 2 3 rfl (by omega) (by decide) (by decide)
    (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
theorem pr32_75 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+32) (cc:p.natDegree<=63)
 (tail:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Cut S ((37*S.U.natDegree+1000)/100):=by
 obtain⟨_,u⟩:=axes72 f hd 32 63 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:Axis S 1 256 63 (256*S.e.natDegree) (256*r):=
   uArP (b:=0) f hd sp ld (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact rect72 u v 75 15 255 256 _ 5 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases g':¬4∣r
 ·exact rect72 u v 75 15 511 256 _ 4 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases g'':¬8∣r
 ·exact rect72 u v 75 7 1023 256 _ 3 (r/4) rfl (by omega) (by use r/8;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 exact rect72 u v 75 3 2047 256 _ 2 3 rfl (by omega) (by decide) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
theorem pr16_75 {a:F} (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192) (sp:Sparse h)
 (ld:l.natDegree=128) (pd:p.natDegree=S.e.natDegree+16) (cc:p.natDegree<=63)
 (tail:(p+C a*(Polynomial.X^16*S.e)).natDegree<p.natDegree)
 (hi:S.e.natDegree+8<(p+C a*(Polynomial.X^16*S.e)).natDegree)
 (ne:(p+C a*(Polynomial.X^16*S.e)).natDegree≠S.e.natDegree+12):
 Cut S ((37*S.U.natDegree+1000)/100):=by
 obtain⟨_,u⟩:=axes72 f hd 16 63 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^16*S.e)).natDegree by omega)
 have v:Axis S 1 512 63 (512*S.e.natDegree) (512*r):=
   uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact rect72 u v 75 7 511 256 _ 3 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases ev:4∣r
 ·omega
 exact rect72 u v 75 3 1023 256 _ 2 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
end
def Cases75 (z y m d:ℤ):Prop:=
 y<=5376\/16384<=y\/(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y)\/(y=4*z+8192/\4096<=d)\/(y=4*z+4096/\2048<=d)\/(y=4*z+4096/\1024<=d/\4*m<=7600+y)\/(y=4*z+12288/\16*m<=69631+y)\/(y<=6912/\4*z+2048<=y)
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem widePass9x79 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,(k=1024\/k=2048\/k=4096)\/k=4608->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 (y<=4*z+8191\/4*z+8193<=y\/19712<=y\/4608<=d\/256*m<=84*y+1023):=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain⟨j,hj⟩:=usv η high6 0 ne
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 by_cases small:y<=4*z+8191
 ·exact Or.inl small
 right
 by_cases high:4*z+8193<=y
 ·exact Or.inl high
 right
 by_cases big:19712<=y
 ·exact Or.inl big
 right
 have pd:p.natDegree=S.e.natDegree+32:=by omega
 obtain⟨a,tail⟩:=trim72 f.en pd (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
 ·left
  apply reb 4608 (Or.inr rfl) (by omega)
  intro i
  have hh:=cash4608x9x79 f sp hz lo i
  omega
 right
 have hh:=bound _ (wideCut9x79 f hd sp ld pd (by omega) tail hi)
 omega
theorem passSq9x79 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 (y<=4*z+16383\/18688<=y\/4096<=d\/3*m<=y):=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain⟨j,hj⟩:=usv η high6 0 ne
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 by_cases small:y<=4*z+16383
 ·exact Or.inl small
 right
 by_cases big:18688<=y
 ·exact Or.inl big
 right
 by_cases high:4*z+16385<=y
 ·right
  obtain⟨g,pd⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=p.natDegree by omega)
  have pad:Offers S 1 0 39 0:=by
   refine⟨1,one_ne_zero,natDegree_one,here S.e,(here_deg S.e).trans (by omega),?_⟩
   intro R _ _ σ x y nil hJ hU he
   rw [map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
  obtain⟨v,u⟩:=axes72 f hd g 72 pd (by omega) (by omega)
  suffices Cut S (S.U.natDegree/3) by have pay:=bound _ this;omega
  by_cases e:g=65
  ·subst g
   exact hiStep9x79 u v pad 72 16 256 528 253 _ (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by rw[f.len];decide) (by omega) (by decide +kernel)
  have gaps:∀q:Fin 73,66<=q.val->
    ∀t:Fin (4+1),0<t.val->512+0<=t.val*8192%(256*q.val)/\t.val*8192%(256*q.val)+512<=256*q.val:=by decide +kernel
  exact hiStep9x79 u v pad 48 4 512 0 156 _ (by decide) (by omega) (by decide)
    (gaps ⟨g,by omega⟩ (by dsimp;omega))
    (by decide) (by rw[f.len];decide) (by omega) (by decide +kernel)
 have pd:p.natDegree=S.e.natDegree+64:=by omega
 obtain⟨a,tail⟩:=trim72 f.en pd (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^64*S.e)).natDegree (S.e.natDegree+48)
 ·left
  apply reb 4096 (Or.inr (Or.inr rfl)) (by omega)
  intro i
  have hh:=uAqA64x9 f sp hz rfl (by decide) lo i
  omega
 right
 have hh:=bound _ (sqCut9x79 f hd sp ld pd (by omega) tail hi)
 omega
theorem passLayer9x79 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ)):
 (4*z+4096<=y\/12800<=y\/y<=6144\/5*m<=7000+y):=by
 by_cases h:4*z+4096<=y
 ·exact .inl h
 right
 by_cases big:12800<=y
 ·exact .inl big
 right
 by_cases sm:y<=6144
 ·exact .inl sm
 right
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 suffices Cut S ((7000+S.U.natDegree)/5) by have hj:=bound _ this;omega
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 ·exact small9x79 f hd le (rank9x79 η) 2205 30 (by omega) (by decide) (by decide) (by omega) (by omega)
 obtain⟨s,pd⟩:=Nat.exists_eq_add_of_le lt.le
 have small:s<16:=by omega
 have top:p.natDegree<=49:=by omega
 obtain⟨u,v⟩:=axes72 f hd s 49 pd (by omega) top
 by_cases g:¬2∣s
 ·exact rect72 u v 12 31 255 126 _ 5 s rfl (by omega) (by use s/2;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases g':¬4∣s
 ·exact rect72 u v 11 15 511 93 _ 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases g'':¬8∣s
 ·exact rect72 u v 12 7 1023 66 _ 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have eq:s=8:=by omega
 subst s
 by_cases q:p.natDegree<=26
 ·obtain⟨u,v⟩:=axes72 f hd 8 26 pd (by decide) q
  exact rect72 u v 10 3 2047 39 _ 2 1 rfl rfl (by decide) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases q':p.natDegree<=32
 ·obtain⟨u,v⟩:=axes72 f hd 8 32 pd (by decide) q'
  exact rect72 u v 10 3 2047 38 _ 2 1 rfl rfl (by decide) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases q'':p.natDegree<=48
 ·obtain⟨u,v⟩:=axes72 f hd 8 48 pd (by decide) q''
  exact rect72 u v 9 3 2047 33 _ 2 1 rfl rfl (by decide) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 exact rect72 u v 15 3 2047 47 _ 2 1 rfl rfl (by decide) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
theorem passMid9x79 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ)):
 (y<=4*z+4096\/4*z+8192<=y\/10753<=y\/100*m<=39*y):=by
 by_cases small:y<=4*z+4096
 ·exact .inl small
 right
 by_cases high:4*z+8192<=y
 ·exact .inl high
 right
 by_cases big:10753<=y
 ·exact .inl big
 right
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 suffices Cut S ((39*S.U.natDegree)/100) by have pay:=bound _ this;omega
 obtain⟨s,pd⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=p.natDegree by omega)
 have ss:17<=s/\s<=31:=by omega
 have top:p.natDegree<=42:=by omega
 obtain⟨u,v⟩:=axes72 f hd s 42 pd (by omega) top
 by_cases g:¬2∣s
 ·exact rect72 u v 9 31 255 129 _ 5 s rfl (by omega) (by use s/2;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases g':¬4∣s
 ·exact rect72 u v 9 15 511 92 _ 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases g'':¬8∣s
 ·exact rect72 u v 8 7 1023 54 _ 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have eq:s=24:=by omega
 subst s
 have pad:Offers S 1 0 39 0:=by
  refine⟨1,one_ne_zero,natDegree_one,here S.e,(here_deg S.e).trans (by omega),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 obtain⟨v,u⟩:=axes72 f hd 24 72 pd (by decide) (by omega)
 exact hiStep9x79 u v pad 82 2 2048 0 232 _ (by decide) (by decide) (by decide)
   (by decide +kernel) (by decide) (by rw[f.len];decide) (by omega) (by decide +kernel)
theorem passSixteen9x79 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 (y<=4*z+4095\/4*z+4097<=y\/16640<=y\/y<=9215\/2048<=d\/3*m<=y):=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain⟨j,hj⟩:=usv η high6 0 ne
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 by_cases small:y<=4*z+4095
 ·exact Or.inl small
 right
 by_cases high:4*z+4097<=y
 ·exact Or.inl high
 right
 by_cases big:16640<=y
 ·exact Or.inl big
 right
 by_cases sm:y<=9215
 ·exact Or.inl sm
 right
 have pd:p.natDegree=S.e.natDegree+16:=by omega
 obtain⟨a,tail⟩:=trim72 f.en pd (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+8)
 ·left
  apply reb 2048 (Or.inr (Or.inl rfl)) (by omega)
  intro i
  have hh:=uAqA f sp hz (Or.inl rfl) (by decide) lo i
  omega
 right
 suffices Cut S (S.U.natDegree/3) by have pay:=bound _ this;omega
 by_cases e12:(p+C a*(Polynomial.X^16*S.e)).natDegree=S.e.natDegree+12
 ·have build (c n r:ℕ) (cc:p.natDegree<=c) (rp:0<r) (rl:r<=S.ℓ)
    (h:n*8192+(256*S.e.natDegree+4096)+(512*S.e.natDegree+6144)+2047<(S.U.natDegree/3+1)*r)
    (k:(n*c+c+2048)*r<(n+1)*2*2*2048):Cut S (S.U.natDegree/3):=by
   obtain⟨u,v⟩:=axes72 f hd 16 c pd (by decide) cc
   have w:Axis S 1 512 c (512*S.e.natDegree) (512*12):=
    uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) e12 (by decide)
   have distinct:Function.Injective (fun t:Fin (n+1)×Fin (1+1)×Fin (1+1)×Fin (2047+1) =>
     t.1.val*8192+t.2.1.val*(256*16)+t.2.2.1.val*(512*12)+t.2.2.2.val):=by
    rintro⟨i,j,l,x⟩ ⟨i',j',l',x'⟩ eq
    change i.val*(4*2048)+j.val*(2*2048)+l.val*(3*2048)+x.val=
       i'.val*(4*2048)+j'.val*(2*2048)+l'.val*(3*2048)+x'.val at eq
    simp only [<-mul_assoc,<-add_mul] at eq
    have ex:=congrArg (fun b:ℕ=>b%2048) eq
    rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at ex
    rw[ex] at eq
    replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<2048 by decide) (Nat.add_right_cancel eq)
    have el:l.val=l'.val:=by
     have hl:l.val=0\/l.val=1:=by omega
     have hl':l'.val=0\/l'.val=1:=by omega
     rcases hl with h|h<;>rcases hl' with h'|h'<;>omega
    have ej:j.val=j'.val:=by omega
    have ei:i.val=i'.val:=by omega
    rw[Fin.ext ei,Fin.ext ej,Fin.ext el,Fin.ext ex]
   exact grid u v w n 1 1 2047 r _ rp rl distinct (by simpa using h) (by simpa [Nat.add_assoc] using k)
  by_cases sm:p.natDegree<=40
  ·exact build 40 10 36 sm (by decide) (by rw[f.len];decide) (by omega) (by decide)
  exact build 64 8 28 (by omega) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have cc:p.natDegree<=64:=by omega
 obtain⟨_,u⟩:=axes72 f hd 16 64 pd (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^16*S.e)).natDegree by omega)
 have v:Axis S 1 512 64 (512*S.e.natDegree) (512*r):=
   uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact rect72 u v 65 7 511 256 _ 3 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases ev:4∣r
 ·omega
 exact rect72 u v 76 3 1023 256 _ 2 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
theorem passTri78 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 (y<=4*z+8191\/4*z+8193<=y\/18176<=y\/4096<=d\/256*m<=88*y+2047):=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain⟨j,hj⟩:=usv η high6 0 ne
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 by_cases small:y<=4*z+8191
 ·exact Or.inl small
 right
 by_cases high:4*z+8193<=y
 ·exact Or.inl high
 right
 by_cases big:18176<=y
 ·exact Or.inl big
 right
 have pd:p.natDegree=S.e.natDegree+32:=by omega
 obtain⟨a,tail⟩:=trim72 f.en pd (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
 ·left
  apply reb 4096 (Or.inr (Or.inr rfl)) (by omega)
  intro i
  have hh:=uAqA f sp hz (Or.inr rfl) (by decide) lo i
  omega
 right
 have hh:=bound _ (pr32Tri78 f hd sp ld pd (by omega) tail hi)
 omega
theorem pass75 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 Cases75 z y m d:=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain⟨j,hj⟩:=usv η high6 0 ne
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 unfold Cases75
 by_cases yu:y<=5376
 ·left;assumption
 right
 by_cases yl:16384<=y
 ·left;assumption
 right
 have easy (h:Cut S ((37*S.U.natDegree+1000)/100)):(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y):=by
  have hh:=bound _ h
  omega
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 ·by_cases hy:y<=9344
  ·obtain⟨a,b⟩:=f.u4e hd (by decide) 36 (by omega)
   have hn:(linear η high6)≠0:=by intro eq;rw[eq,natDegree_zero] at hd;omega
   have u:Axis S 1 0 36 0 8192:=⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨_,hn,hd,b⟩⟩
   have v:Axis S 0 256 0 (256*S.e.natDegree) 128:=(f.axes rfl (c:=72) (by omega) (by omega)).2
   have hh:=bound _ (rect72 u v 9 63 127 181 ((4*S.U.natDegree+1500)/10) 6 1 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inl ⟨hy,by omega⟩
  have hh:=bound _ (smallLayer f hd le (rank72 η) 1386 11 (B:=(17770+3*S.U.natDegree)/11) (by omega) (by decide) (by decide) (by omega) (by omega))
  exact .inr (.inl ⟨by omega,by omega⟩)
 obtain⟨s,pd⟩:=Nat.exists_eq_add_of_le lt.le
 have deg:S.U.natDegree=256*p.natDegree:=by omega
 by_cases ne:¬16∣s
 ·by_cases hy:y<=9344
  ·obtain⟨u,v⟩:=axes72 f hd s 36 pd (by omega) (by omega)
   by_cases gg0:¬2∣s
   ·have hh:=bound _ (rect72 u v 10 31 255 146 ((4*S.U.natDegree+1500)/10) 5 (s/1) rfl (by omega) (by use s/2;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨hy,by omega⟩
   by_cases gg1:¬4∣s
   ·have hh:=bound _ (rect72 u v 10 15 511 103 ((4*S.U.natDegree+1500)/10) 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨hy,by omega⟩
   by_cases gg2:¬8∣s
   ·have hh:=bound _ (rect72 u v 10 7 1023 65 ((4*S.U.natDegree+1500)/10) 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨hy,by omega⟩
   by_cases lo:y<=6912
   ·exact .inr (.inr (.inr (.inr (.inr (.inr ⟨lo,by omega⟩)))))
   have hh:=bound _ (rect72 u v 11 3 2047 40 ((4*S.U.natDegree+1500)/10) 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inl ⟨hy,by omega⟩
  obtain⟨u,v⟩:=axes72 f hd s 63 pd (by omega) (by omega)
  by_cases gg0:¬2∣s
  ·have hh:=bound _ (rect72 u v 12 31 255 105 ((17770+3*S.U.natDegree)/11) 5 (s/1) rfl (by omega) (by use s/2;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  by_cases gg1:¬4∣s
  ·have hh:=bound _ (rect72 u v 11 15 511 81 ((17770+3*S.U.natDegree)/11) 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  by_cases gg2:¬8∣s
  ·have hh:=bound _ (rect72 u v 11 7 1023 57 ((17770+3*S.U.natDegree)/11) 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  have hh:=bound _ (rect72 u v 9 3 2047 31 ((17770+3*S.U.natDegree)/11) 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
  exact .inr (.inl ⟨by omega,by omega⟩)
 by_cases eq:s=32
 ·subst s
  obtain⟨a,tail⟩:=trim72 f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
  ·refine Or.inr (Or.inr (Or.inl ⟨by omega,reb 4096 (Or.inr (Or.inr rfl)) (by omega) ?_⟩))
   intro i
   have hh:=uAqA f sp hz (Or.inr rfl) (by decide) lo i
   omega
  exact(easy (pr32_75 f hd sp ld pd (by omega) tail hi)).imp_right Or.inl
 by_cases e:s=16
 ·subst s
  obtain⟨a,tail⟩:=trim72 f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+8)
  ·refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,reb 2048 (Or.inr (Or.inl rfl)) (by omega) ?_⟩)))
   intro i
   have hh:=uAqA f sp hz (Or.inl rfl) (by decide) lo i
   omega
  by_cases e12:(p+C a*(Polynomial.X^16*S.e)).natDegree=S.e.natDegree+12
  ·have dr:1024<=d:=by
    refine reb 1024 (Or.inl rfl) (by omega) ?_
    intro i
    have hh:=uAqA f sp hz (Or.inl rfl) (by decide) (le_of_eq e12) i
    omega
   refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,dr,?_⟩))))
   by_cases e36:p.natDegree<=36
   ·obtain⟨u,_⟩:=axes72 f hd 16 36 pd (by decide) (by omega)
    have v:Axis S 1 512 36 (512*S.e.natDegree) (512*12):=
     uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) e12 (by decide)
    have hh:=bound _ (rect72 u v 17 3 2047 53 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    omega
   by_cases e46:p.natDegree<=46
   ·obtain⟨u,_⟩:=axes72 f hd 16 46 pd (by decide) (by omega)
    have v:Axis S 1 512 46 (512*S.e.natDegree) (512*12):=
     uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) e12 (by decide)
    have hh:=bound _ (rect72 u v 21 3 2047 57 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    omega
   obtain⟨u,_⟩:=axes72 f hd 16 63 pd (by decide) (by omega)
   have v:Axis S 1 512 63 (512*S.e.natDegree) (512*12):=
    uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) e12 (by decide)
   have hh:=bound _ (rect72 u v 18 3 2047 46 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   omega
  exact(easy (pr16_75 f hd sp ld pd (by omega) tail hi e12)).imp_right Or.inl
 have he:s=48:=by omega
 obtain⟨u,v⟩:=axes72 f hd s 63 pd (by omega) (by omega)
 have hh:=bound _ (rect72 u v 8 1 4095 16 ((69631+S.U.natDegree)/16) 1 3 rfl (by omega) (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
 exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))))
end
def Cases (z y m d:ℤ):Prop:=
 (y<=7000\/13568<=y\/11*m<=20480+3*y \/
 (4*z+8192<=y/\4096<=d)\/(4*z+4096<=y/\y<=8448) \/
 (4*z+4096<=y/\y<=8960/\15*m<=61439+y/\1024<=d) \/
 (4*z+4096<=y/\9216<=y/\15*m<=61439+y/\1024<=d) \/
 (4*z+4096<=y/\9472<=y/\15*m<=61439+y) \/
 (4*z+4096<=y/\10240<=y/\13*m<=53247+y)) /\
 (y<=5376\/16384<=y\/(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y)\/(y=4*z+8192/\4096<=d)\/(y=4*z+4096/\2048<=d)\/(y=4*z+4096/\1024<=d/\4*m<=7600+y)\/(y=4*z+12288/\16*m<=69631+y)\/(y<=6912/\4*z+2048<=y)) /\
 ((y<=4*z+8191\/4*z+8193<=y\/18176<=y\/4096<=d\/256*m<=88*y+2047) /\
 (y<=4*z+8191\/4*z+8193<=y\/19712<=y\/4608<=d\/256*m<=84*y+1023)) /\
 (y<=4*z+4095\/4*z+4097<=y\/9216<=y\/2048<=d\/100*m<=37*y+1000\/(1024<=d/\37*m<=81919+3*y)) /\
 (y<=4*z+16383\/18688<=y\/4096<=d\/3*m<=y) /\
 (4*z+4096<=y\/12800<=y\/y<=6144\/5*m<=7000+y) /\
 (y<=4*z+4096\/4*z+8192<=y\/10753<=y\/100*m<=39*y) /\
 (y<=4*z+4095\/4*z+4097<=y\/16640<=y\/y<=9215\/2048<=d\/3*m<=y)
theorem gain72 (f:ℕ→ℤ) (y z:ℤ) (nn:0<=y-4*z)
 (cap:∀i,f i<=8*z+(y-4*z)):
 ∃d:ℤ,0<=d/\0<=y-4*z-d/\(∀i,f i<=8*z+(y-4*z-d)) /\
 (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d):=by
 by_cases a:4*z+4096<=y /\ ∀i,f i<=8*z+(y-4*z-4096)
 ·exact⟨4096,by decide,by omega,a.2,by intros;omega⟩
 by_cases c:4*z+2048<=y /\ ∀i,f i<=8*z+(y-4*z-2048)
 ·refine⟨2048,by decide,by omega,c.2,?_⟩
  rintro k (rfl|rfl|rfl) low ok
  ·decide
  ·exact le_rfl
  ·exact False.elim (a ⟨low,ok⟩)
 by_cases b:4*z+1024<=y /\ ∀i,f i<=8*z+(y-4*z-1024)
 ·refine⟨1024,by decide,by omega,b.2,?_⟩
  rintro k (rfl|rfl|rfl) low ok
  ·exact le_rfl
  ·exact False.elim (c ⟨low,ok⟩)
  ·exact False.elim (a ⟨low,ok⟩)
 refine⟨0,by decide,by omega,by simpa using cap,?_⟩
 rintro k (rfl|rfl|rfl) low ok
 ·exact False.elim (b ⟨low,ok⟩)
 ·exact False.elim (c ⟨low,ok⟩)
 ·exact False.elim (a ⟨low,ok⟩)
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem passCube9x79 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 (y<=4*z+4095\/4*z+4097<=y\/9216<=y\/2048<=d\/100*m<=37*y+1000\/(1024<=d/\37*m<=81919+3*y)):=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain⟨j,hj⟩:=usv η high6 0 ne
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 by_cases small:y<=4*z+4095
 ·exact Or.inl small
 right
 by_cases high:4*z+4097<=y
 ·exact Or.inl high
 right
 by_cases big:9216<=y
 ·exact Or.inl big
 right
 have pd:p.natDegree=S.e.natDegree+16:=by omega
 obtain⟨a,tail⟩:=trim72 f.en pd (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+8)
 ·left
  apply reb 2048 (Or.inr (Or.inl rfl)) (by omega)
  intro i
  have hh:=uAqA f sp hz (Or.inl rfl) (by decide) lo i
  omega
 right
 by_cases e12:(p+C a*(Polynomial.X^16*S.e)).natDegree=S.e.natDegree+12
 ·right
  constructor
  ·apply reb 1024 (Or.inl rfl) (by omega)
   intro i
   have hh:=uAqA f sp hz (Or.inl rfl) (by decide) (le_of_eq e12) i
   omega
  obtain⟨u,v⟩:=axes72 f hd 16 35 pd (by decide) (by omega)
  have w:Axis S 1 512 35 (512*S.e.natDegree) (512*12):=
   uArP (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) e12 (by decide)
  have distinct:Function.Injective (fun t:Fin (10+1)×Fin (1+1)×Fin (1+1)×Fin (2047+1) =>
    t.1.val*8192+t.2.1.val*(256*16)+t.2.2.1.val*(512*12)+t.2.2.2.val):=by
   rintro⟨i,j,l,x⟩ ⟨i',j',l',x'⟩ eq
   change i.val*(4*2048)+j.val*(2*2048)+l.val*(3*2048)+x.val=
      i'.val*(4*2048)+j'.val*(2*2048)+l'.val*(3*2048)+x'.val at eq
   simp only [<-mul_assoc,<-add_mul] at eq
   have ex:=congrArg (fun b:ℕ=>b%2048) eq
   rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at ex
   rw[ex] at eq
   replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<2048 by decide) (Nat.add_right_cancel eq)
   have el:l.val=l'.val:=by
    have hl:l.val=0\/l.val=1:=by omega
    have hl':l'.val=0\/l'.val=1:=by omega
    rcases hl with h|h<;>rcases hl' with h'|h'<;>omega
   have ej:j.val=j'.val:=by omega
   have ei:i.val=i'.val:=by omega
   rw[Fin.ext ei,Fin.ext ej,Fin.ext el,Fin.ext ex]
  have hh:=bound _ (grid u v w 10 1 1 2047 37 ((81919+3*S.U.natDegree)/37)
    (by decide) (by rw[f.len];decide) distinct (by omega) (by decide))
  omega
 left
 have hh:=bound _ (pr16_75 f hd sp ld pd (by omega) tail hi e12)
 omega
theorem pass72 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (rebWide:∀k:ℤ,(k=1024\/k=2048\/k=4096)\/k=4608->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 Cases z y m d:=by
 have reb:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d:=fun k ok=>rebWide k (.inl ok)
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain⟨j,hj⟩:=usv η high6 0 ne
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 unfold Cases
 refine⟨?_,pass75 η f z y m d ze ye bound reb,⟨passTri78 η f z y m d ze ye bound reb,widePass9x79 η f z y m d ze ye bound rebWide⟩,passCube9x79 η f z y m d ze ye bound reb,passSq9x79 η f z y m d ze ye bound reb,passLayer9x79 η f z y m ze ye bound,passMid9x79 η f z y m ze ye bound,passSixteen9x79 η f z y m d ze ye bound reb⟩
 by_cases yu:y<=7000
 ·left;assumption
 right
 by_cases yl:13568<=y
 ·left;assumption
 right
 have narrow (ht:Cut S ((20480+3*S.U.natDegree)/11)):11*m<=20480+3*y:=by
  have:=bound _ ht
  omega
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 ·left
  exact narrow (smallLayer f hd le (rank72 η) 1166 11 (by omega) (by decide) (by decide) (by omega) (by omega))
 obtain⟨s,pd⟩:=Nat.exists_eq_add_of_le lt.le
 by_cases ne:¬16∣s
 ·exact Or.inl (narrow (uAi8 f hd s pd (by omega) (by omega) ne (by omega)))
 by_cases eq:s=32
 ·subst s
  obtain⟨a,tail⟩:=trim72 f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
  ·refine Or.inr (Or.inl ⟨by omega,reb 4096 (Or.inr (Or.inr rfl)) (by omega) ?_⟩)
   intro i
   have hh:=uAqA f sp hz (Or.inr rfl) (by decide) lo i
   omega
  exact .inl (narrow (uCR3 f hd sp ld pd (by omega) tail hi))
 have cases:s=16\/s=48:=by omega
 by_cases far:40<=p.natDegree
 ·have hh:=bound _ (base48 f hd s pd cases (by omega))
  exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))))
 have t:=bound _ (base16 f hd s pd cases (by omega))
 have e:s=16:=by omega
 subst s
 by_cases high:37<=p.natDegree
 ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩)))))
 by_cases early:p.natDegree<=33
 ·exact .inr (.inr (.inl ⟨by omega,by omega⟩))
 obtain⟨a,tail⟩:=trim72 f.en pd (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+12)
 ·have drop:1024<=d:=by
   refine reb 1024 (Or.inl rfl) (by omega) ?_
   intro i
   have hh:=uAqA f sp hz (Or.inl rfl) (by decide) lo i
   omega
  right;right;right
  obtain small|big:=le_or_gt p.natDegree 35
  ·exact .inl ⟨by omega,by omega,by omega,drop⟩
  exact .inr (.inl ⟨by omega,by omega,by omega,drop⟩)
 exact .inl (narrow (uCR2 f hd sp ld pd (by omega) tail hi))
end ProximityPrize.SubmissionBinaryLower.ucG.umB
