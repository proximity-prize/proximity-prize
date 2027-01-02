import ProximityPrize.SubmissionBinaryLower.ProbeHasse72
import ProximityPrize.SubmissionBinaryLower.DropHasse72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.DE.umB
open Polynomial Fq ufC
section
open Fq uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {D P B:ℕ} {h l p:F[X]}
abbrev b1p:=Fin 4×Fin 8
def ccg (h l:F[X]) (a b:F) (i:b1p):F[X]:=
 C a^(3-i.1.val)*(C a*h-C b)^i.1.val*l^i.2.val
lemma iIb (f:Frame S P D h l p) (E:h.natDegree=D)
 (bound:p.natDegree<=S.e.natDegree)
 (n:∀a b:F,a≠0->aoe P (ccg h l a b)) (k r:ℕ)
 (g:3*S.e.natDegree+k<=B) (s:0<r) (low:r<=P)
 (high:3*D+7*S.U.natDegree+k<(B+1)*r)
 (m:(3*S.e.natDegree+k+1)*r<32*(k+1)):Pb S B:=by
 by_contra G
 let c:=S.e.natDegree
 let v:=S.e^S.ℓ
 let t:=OX S.e*C h-OX p
 let W (i:b1p):F[X][X]:=OX S.e^(3-i.1.val)*t^i.1.val*C (l^i.2.val)
 let T (i:b1p):F[X]:=h^i.1.val*(S.U^i.2.val*v^(7-i.2.val))
 have u:t.natDegree<=c:=by
  apply(natDegree_sub_le _ _).trans
  exact max_le ((natDegree_mul_C_le _ _).trans (aev _)) ((aev p).trans bound)
 have o:(OX S.e).natDegree<=c:=aev _
 have d (i:b1p):(3-i.1.val)*c+i.1.val*c=3*c:=by
  rw[<-add_mul,Nat.sub_add_cancel (by omega)]
 apply via (c:=3*c) G W T (3*D+7*S.U.natDegree) 3 (7*S.ℓ) _ _ _ _ g s
    (by rw[f.len];exact low) high (by simpa [b1p] using m)
 ·intro i
  refine(natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw[natDegree_pow,natDegree_pow,<-d i]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ o) (Nat.mul_le_mul_left _ u)
 ·intro i
  have J:v.natDegree<=S.U.natDegree:=by
   unfold v
   rw[natDegree_pow,f.len,f.top];omega
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_mul_le.trans ?_))
  ·rw[natDegree_pow,E];exact Nat.mul_le_mul_right _ (by omega)
  rw[natDegree_pow,natDegree_pow]
  refine(Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ J)).trans ?_
  rw[<-add_mul,Nat.add_sub_of_le (by omega)]
 ·intro R _ _ σ x y nil w z K i
  have ej:(S.e.eval₂ σ x)*((eval₂RingHom σ (x+y)) h)=see σ x y t:=by
   rw[f.ej,eval₂_add,eval₂_mul] at w
   rw[coe_eval₂RingHom,f.high R σ x y]
   unfold t
   rw[map_sub,map_mul,ajZ,ats,ajZ]
   linear_combination w
  obtain⟨j,hj'⟩:=f.pow
  have q:=nil
  rw[f.len,hj'] at q
  have A:(eval₂RingHom σ (x+y)) v=(S.e.eval₂ σ x)^S.ℓ:=by
   unfold v
   rw[map_pow,f.len,hj',coe_eval₂RingHom,axz σ x y j q]
  have eu:(eval₂RingHom σ (x+y)) S.U=(S.e.eval₂ σ x)^S.ℓ*l.eval₂ σ y:=by
   rw[f.eu,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.len,hj'] at z
   rw[f.eu,map_add,map_mul,map_pow,map_pow,f.len,hj']
   simp only[coe_eval₂RingHom,axz σ x y j q,f.low R σ x y]
   linear_combination z
  unfold T W
  rw[map_mul,map_pow,map_mul,map_pow,map_pow,A,eu,map_mul,map_mul,map_pow,map_pow,
    ajZ,ats,eval₂_pow,<-ej]
  have H:(S.e.eval₂ σ x)^(3-i.1.val)*(S.e.eval₂ σ x)^i.1.val=(S.e.eval₂ σ x)^3:=by
   rw[<-pow_add,Nat.sub_add_cancel (by omega)]
  have I:((S.e.eval₂ σ x)^S.ℓ)^i.2.val*((S.e.eval₂ σ x)^S.ℓ)^(7-i.2.val)=(S.e.eval₂ σ x)^(7*S.ℓ):=by
   rw[<-pow_add,Nat.add_sub_of_le (by omega),pow_mul']
  rw[mul_pow,mul_pow,<-H,<-I]
  ring
 ·rw[f.len]
  have top:(fun i:b1p=>(W i).coeff (3*c))=ccg h l (S.e.coeff c) (p.coeff c):=by
   funext i
   unfold W ccg
   rw[coeff_mul_C,<-d i,coeff_mul_add_eq_of_natDegree_le
    (natDegree_pow_le_of_le _ o) (natDegree_pow_le_of_le _ u),
    coeff_pow_of_natDegree_le o,coeff_pow_of_natDegree_le u]
   simp[t,OX,coeff_sub,coeff_mul_C,coeff_map]
  rw[top]
  exact n _ _ (leadingCoeff_ne_zero.mpr f.en)
lemma iNx (η:BF64 →+* F) (a b:F) (w:b1p->F)
 (e:(Polynomial.X:F[X])^256∣∑i,C (w i)*ccg (linear η FY) (linear η Ih) a b i):
 (Polynomial.X:F[X])^32∣∑i,C (w i)*ccg (linear η aZI) Polynomial.X a b i:=by
 let I:=Ideal.span ({((Polynomial.X:F[X])^32)}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 let z:F →+* A:=q.comp C
 rw[<- Ideal.mem_span_singleton,<- Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with m|h
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=h
 letI:CharP A 2:=charP_of_injective_ringHom z.injective 2
 let y:=q Polynomial.X
 let τ:=z.comp η
 let x:=leval τ b7i y
 have c:y^32=0:=by
  unfold y
  rw[<-map_pow];exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have k:x^256=0:=by
  rw[show 256=32*8 by decide,pow_mul,eLz _ _ _ c,zero_pow (by decide)]
 let ρ:=eval₂RingHom z x
 have j:ρ (linear η Ih)=q Polynomial.X:=by
  rw[show ρ (linear η Ih)=(linear η Ih).eval₂ z x from rfl,u0T]
  exact(ei9 τ _ c).1
 have f:ρ (linear η FY)=q (linear η aZI):=by
  have l:eval₂RingHom z y=q:=by ext<;>simp[z,y]
  conv=>rhs;rw[<-l]
  simp only[ρ,coe_eval₂RingHom,u0T]
  exact(ei9 τ _ c).2
 have d (a:F):ρ (C a)=q (C a):=by simp[ρ,z]
 obtain⟨g,hg⟩:=e
 have s:=congrArg ρ hg
 rw[map_mul,map_pow,show ρ Polynomial.X=x by simp[ρ],k,zero_mul] at s
 simpa only[ccg,map_sum,map_mul,map_sub,map_pow,j,f,d] using s
lemma eoy (W:Fin 8->F[X]) (f:(Polynomial.X:F[X])^32∣∑i,W i*Polynomial.X^i.val)
 (m:ℕ) (g:8<=m) (e:m<=24)
 (c:∀t:Fin 8,∀n:ℕ,m<n+8->n<m+8->n≠m->(n<m->(W t).coeff m=0)->(W t).coeff n=0):
 ∀j:Fin 8,(W j).coeff m=0:=by
 have a (b:ℕ) (j:Fin 8) (lt:7<j.val+b):(W j).coeff m=0:=by
  induction b generalizing j with
  | zero=>omega
  | succ b ih=>
   have h:=X_pow_dvd_iff.mp f (m+j.val) (by omega)
   rw[finsetSum_coeff,Finset.sum_eq_single j] at h
   ·rwa[coeff_mul_X_pow',if_pos (by omega),Nat.add_sub_cancel] at h
   ·intro i _ k
    have d:=Fin.val_ne_of_ne k
    rw[coeff_mul_X_pow',if_pos (by omega)]
    exact c i _ (by omega) (by omega) (by omega) (fun _=>ih i (by omega))
   ·simp
 exact fun j=>a 8 j (by omega)
lemma fJC (p q:F[X])
 (f:∀n:ℕ,8<n->n<32->n≠16->p.coeff n=0)
 (g:∀n:ℕ,8<n->n<32->n≠16->q.coeff n=0)
 (n:ℕ) (k:24<=n) (l:n<32):
 (p*q).coeff n=if n=24 then p.coeff 8*q.coeff 16+p.coeff 16*q.coeff 8 else 0:=by
 have c (i j:ℕ) (ij:i+j=n) (a:i≠8\/j≠16) (b:i≠16\/j≠8):
     p.coeff i*q.coeff j=0:=by
  by_cases h:8 < i/\i≠16
  ·rw[f i h.1 (by omega) h.2,zero_mul]
  rw[g j (by omega) (by omega) (by omega),mul_zero]
 rw[Polynomial.coeff_mul]
 split
 ·rename_i e
  let s:Finset (ℕ×ℕ):={(8,16),(16,8)}
  have d:s⊆Finset.antidiagonal n:=by rw[e];unfold s;decide
  rw[<-Finset.sum_subset d]
  ·simp[s]
  rintro⟨i,j⟩ mem ne
  have ij:i+j=n:=Finset.mem_antidiagonal.mp mem
  simp[s] at ne
  apply c _ _ ij<;>omega
 ·rename_i e
  apply Finset.sum_eq_zero
  rintro⟨i,j⟩ mem
  have ij:i+j=n:=Finset.mem_antidiagonal.mp mem
  apply c _ _ ij<;>omega
lemma itw (p:F[X]) (a:F) (r:a≠0)
 (f:∀n:ℕ,8<n->n<32->n≠16->p.coeff n=0)
 (g:∀n:ℕ,8<n->n<32->n≠16->(p^2).coeff n=0)
 (o:p.coeff 8*(p^2).coeff 16-p.coeff 16*(p^2).coeff 8≠0)
 (w:b1p->F)
 (B:(Polynomial.X:F[X])^32∣∑i,C (w i)*(C a^(3-i.1.val)*p^i.1.val*Polynomial.X^i.2.val)):
 ∀i,w i=0:=by
 let q:=p^2
 let W (t:Fin 8):F[X]:=C (w (0,t)*a^3)+C (w (1,t)*a^2)*p+C (w (2,t)*a)*q+C (w (3,t))*(p*q)
 have d:(Polynomial.X:F[X])^32∣∑t:Fin 8,W t*Polynomial.X^t.val:=by
  rw[Fintype.sum_prod_type,Finset.sum_comm] at B
  convert B using 1
  apply Finset.sum_congr rfl
  intro t _
  rw[Fin.sum_univ_four]
  simp only[W,q,Fin.val_zero,Fin.val_one,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,
    Nat.sub_zero,show 3-1=2 by decide,show 3-2=1 by decide,show 3-3=0 by decide,map_mul,map_pow]
  ring
 have x (t:Fin 8) (n:ℕ) (pos:n≠0):(W t).coeff n=
   w (1,t)*a^2*p.coeff n+w (2,t)*a*q.coeff n+w (3,t)*(p*q).coeff n:=by
  simp only[W,coeff_add,coeff_C_mul,coeff_C,if_neg pos,zero_add]
 have k (t:Fin 8):(W t).coeff 24=0->w (3,t)=0:=by
  rw[x t _ (by decide),f 24 (by decide) (by decide) (by decide),show q.coeff 24=0 from g 24 (by decide) (by decide) (by decide),
    fJC p q f g 24 le_rfl (by decide),if_pos rfl,mul_zero,mul_zero,zero_add,zero_add]
  intro l
  apply(mul_eq_zero.mp l).resolve_right
  intro s
  have J:=CharTwo.add_self_eq_zero (p.coeff 16*q.coeff 8)
  apply o
  change p.coeff 8*q.coeff 16-p.coeff 16*q.coeff 8=0
  linear_combination s-J
 have A (t:Fin 8):w (3,t)=0:=by
  apply k
  refine eoy W d 24 (by decide) le_rfl ?_ t
  intro u n D E m c
  rw[x u n (by omega),f n (by omega) (by omega) (by omega),show q.coeff n=0 from g n (by omega) (by omega) (by omega),mul_zero,mul_zero,zero_add,zero_add]
  by_cases h:n<24
  ·rw[k u (c h),zero_mul]
  rw[fJC p q f g n (by omega) (by omega),if_neg m,mul_zero]
 have b (t:Fin 8) (n:ℕ) (pos:n≠0):(W t).coeff n=w (1,t)*a^2*p.coeff n+w (2,t)*a*q.coeff n:=by
  rw[x t _ pos,A,zero_mul,add_zero]
 have z:=eoy W d 16 (by decide) (by decide) (by
  intro t n D E m _
  rw[b t _ (by omega),f n (by omega) (by omega) m,show q.coeff n=0 from g n (by omega) (by omega) m,mul_zero,mul_zero,zero_add])
 have e (t:Fin 8) (l:(W t).coeff 8=0):w (1,t)=0/\w (2,t)=0:=by
  have y:=z t
  rw[b t 8 (by decide)] at l
  rw[b t 16 (by decide)] at y
  change p.coeff 8*q.coeff 16-p.coeff 16*q.coeff 8≠0 at o
  constructor
  ·apply(mul_eq_zero.mp (show w (1,t)*a^2=0 from (mul_eq_zero.mp (show
     (p.coeff 8*q.coeff 16-p.coeff 16*q.coeff 8)*(w (1,t)*a^2)=0 by
      linear_combination q.coeff 16*l-q.coeff 8*y)).resolve_left o)).resolve_right (pow_ne_zero _ r)
  ·apply(mul_eq_zero.mp (show w (2,t)*a=0 from (mul_eq_zero.mp (show
     (p.coeff 8*q.coeff 16-p.coeff 16*q.coeff 8)*(w (2,t)*a)=0 by
      linear_combination p.coeff 8*y-p.coeff 16*l)).resolve_left o)).resolve_right r
 have I:=eoy W d 8 le_rfl (by decide) (by
  intro t n D E m c
  rw[b t _ (by omega)]
  by_cases h:n<8
  ·obtain⟨a1,a2⟩:=e t (c h)
   rw[a1,a2,zero_mul,zero_mul,zero_mul,zero_mul,add_zero]
  rw[f n (by omega) (by omega) (by omega),show q.coeff n=0 from g n (by omega) (by omega) (by omega),mul_zero,mul_zero,add_zero])
 have G (t:Fin 8):w (1,t)=0:=(e t (I t)).1
 have H (t:Fin 8):w (2,t)=0:=(e t (I t)).2
 rintro⟨i,j⟩
 fin_cases i
 ·have v:=X_pow_dvd_iff.mp d j.val (by omega)
  simp only[W,G,H,A,zero_mul,map_zero,add_zero,finsetSum_coeff,coeff_C_mul,coeff_X_pow] at v
  simp only[Fin.val_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at v
  exact(mul_eq_zero.mp v).resolve_right (pow_ne_zero _ r)
 ·exact G j
 ·exact H j
 ·exact A j
lemma fGI (η:BF64 →+* F) (xs:List BF64) (n:ℕ)
 (c:8<n) (b:n<32) (e:n≠16):(linear η xs).coeff n=0:=by
 by_contra d
 obtain⟨k,hk⟩:=usv η xs n d
 obtain h|h:=lt_or_ge k 5
 ·interval_cases k<;>norm_num at hk<;>omega
 have a:2^5<=(2:ℕ)^k:=Nat.pow_le_pow_right (by decide) h
 norm_num at a
 omega
lemma iOy (η:BF64 →+* F) (a b:F) (j:a≠0):
 aoe 256 (ccg (linear η FY) (linear η Ih) a b):=by
 intro w m
 have z:=iNx η a b w m
 let p:=C a*linear η aZI-C b
 have k:p^2=C (a^2)*linear η (shift 1 aZI)-C (b^2):=by
  unfold p
  rw[sub_pow_char,mul_pow,<-map_pow,<-map_pow,show (linear η aZI)^2=linear η (shift 1 aZI) from ujc η 1 aZI]
 refine itw p a j ?_ ?_ ?_ w z
 ·intro n h g ne
  unfold p
  rw[coeff_sub,coeff_C_mul,fGI η _ n h g ne,coeff_C,if_neg (by omega),mul_zero,sub_zero]
 ·intro n h g ne
  rw[k,coeff_sub,coeff_C_mul,fGI η _ n h g ne,coeff_C,if_neg (by omega),mul_zero,sub_zero]
 ·let c:=η (Gg aZI 3)
  let d:=η (Gg aZI 4)
  let e:=η (Gg (shift 1 aZI) 3)
  let f:=η (Gg (shift 1 aZI) 4)
  have l:c*f-d*e≠0:=by
   apply sub_ne_zero.mpr
   unfold c d e f
   rw[<-map_mul,<-map_mul]
   apply η.injective.ne
   decide +kernel
  rw[k]
  unfold p
  simp only[coeff_sub,coeff_C_mul,coeff_C,if_neg (by decide:(8:ℕ)≠0),if_neg (by decide:(16:ℕ)≠0),sub_zero]
  simp only[show (8:ℕ)=2^3 by decide,show (16:ℕ)=2^4 by decide,uek]
  convert mul_ne_zero (pow_ne_zero 3 j) l using 1
  unfold c d e f
  ring
end
end
section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
lemma eoe {d U:ℕ} (u:abG S 0 256 0 d 8192) (v:abG S 1 256 76 d U)
 (w:ahm S 1 0 44 0) (n k b M:ℕ) (N:0<k) (cap:k+b<=1024) (q:b<=n*32)
 (r:∀t:Fin (n+1),0<t.val->k+b<=t.val*U%8192/\t.val*U%8192+k<=8192)
 (K:U<=8192) (J:256<=S.ℓ) (y:84*(d+8192)+1023<(M+1)*256)
 (f:(n*76+k)*256<(∑ l:Fin (n+1),(85-l.val)*(if l.val=0 then k+b else k))):Pb S M:=by
 let W (l:Fin (n+1)):=if l.val=0 then k+b else k
 let I:=Σ l:Fin (n+1),Fin (85-l.val)×Fin (W l)
 let T (z:I):=84*d+(z.2.1.val*8192+z.1.val*U+z.2.2.val)
 have c (z:I):ahm S n (84*256) (n*76+k-1) (T z):=by
  obtain⟨l,i,x⟩:=z
  have G:=i.isLt
  have g:=x.isLt
  unfold W at g
  have j:=u.mix (84-l.val) ⟨i.val,by omega⟩
  have m:=v.2.pow l.val
  have o:=w.pow (n-l.val)
  have h:=(((j.mul m).mul o).shift x.val)
  have A:l.val<=84:=by omega
  have e:(84-l.val)*d+l.val*d=84*d:=by rw[<-Nat.add_mul,Nat.sub_add_cancel A]
  simp only[mul_zero,mul_one,zero_add,add_zero,mul_add] at h
  dsimp only[T]
  convert h.raise (c':=n*76+k-1) (by split at g<;>omega) using 1<;>omega
 have a (l:Fin (n+1)) (x:Fin (W l)):x.val<k+b:=by
  have h:=x.isLt
  unfold W at h
  split at h<;>omega
 have p (l l':Fin (n+1)) (i i':ℕ) (x:Fin (W l)) (x':Fin (W l')) (B:l.val<l'.val)
   (eq:i*8192+l.val*U+x.val=i'*8192+l'.val*U+x'.val):False:=by
  have g:=a l x
  have s:x'.val<k:=by
   have e:W l'=k:=by unfold W;exact if_neg (by omega)
   exact lt_of_lt_of_eq x'.isLt e
  let t:Fin (n+1):=⟨l'.val-l.val,by omega⟩
  obtain⟨lo,G⟩:=r t (by dsimp[t];omega)
  have L:t.val*U+l.val*U=l'.val*U:=by rw[<-Nat.add_mul];congr 1;dsimp[t];omega
  have h:=Nat.mod_add_div (t.val*U) 8192
  omega
 apply b0t T c 256 M (by decide) J
 ·rintro⟨l,i,x⟩ ⟨l',i',x'⟩ eq
  dsimp only[T] at eq
  replace eq:=Nat.add_left_cancel eq
  have A:l=l':=by
   apply Fin.ext
   rcases lt_trichotomy l.val l'.val with B|C|E
   ·exact(p l l' _ _ x x' B eq).elim
   ·exact C
   ·exact(p l' l _ _ x' x E eq.symm).elim
  subst l'
  have g:=a l x
  have s:=a l x'
  have H:i.val=i'.val:=by omega
  have D:x.val=x'.val:=by omega
  rw[Fin.ext H,Fin.ext D]
 ·rintro⟨l,i,x⟩
  dsimp only[T]
  have g:=a l x
  have h:=Nat.mul_le_mul_left l.val K
  omega
 ·rw[Nat.sub_add_cancel (by omega:1<=n*76+k)]
  simp only[I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact f
lemma iup {a:F} (f:Frame S 256 8192 h l p) (k:h.natDegree=8192) (sp:aa5 h)
 (o:l.natDegree=128) (s:p.natDegree=S.e.natDegree+32) (n:p.natDegree<=76)
 (m:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)
 (B:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Pb S ((84*S.U.natDegree+1023)/256):=by
 obtain⟨_,u⟩:=aDU f k 32 76 s (by decide) n
 have D:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:abG S 1 256 76 (256*S.e.natDegree) (256*r):=
   bxN (b:=0) f k sp o (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 have d:ahm S 1 0 44 0:=by
  refine⟨1,one_ne_zero,natDegree_one,OX S.e,(aev S.e).trans (by omega),?_⟩
  intro R _ _ σ x y nil w z A
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 by_cases j:r=21\/r=31
 ·exact eoe u v d 15 256 480 _ (by decide) (by decide) (by decide)
   (by rcases j with rfl|rfl<;>decide +kernel) (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 by_cases c:r=24
 ·exact eoe u v d 3 1024 0 _ (by decide) (by decide) (by decide)
   (by rw[c];decide +kernel) (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 have g:∀q:Fin 32,17<=q.val->q.val≠21->q.val≠24->q.val≠31->
   ∀t:Fin (4+1),0<t.val->512+0<=t.val*(256*q.val)%8192/\t.val*(256*q.val)%8192+512<=8192:=by decide +kernel
 exact eoe u v d 4 512 0 _ (by decide) (by decide) (by decide)
   (g ⟨r,by omega⟩ (by dsimp;omega) (by dsimp;omega) c (by dsimp;omega))
   (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
lemma iPE {s b:ℕ} {a:F} (f:Frame S 256 8192 h l p)
 (sp:aa5 h) (w:h.coeff 0=0) (d:s=64)
 (z:1<=b) (x:(p+C a*(Polynomial.X^s*S.e)).natDegree<=S.e.natDegree+b)
 (i:ℕ):(Ny i S.J S.e).natDegree<=2*S.e.natDegree+b:=by
 let m:=h+C a*Polynomial.X^s
 let q:=p+C a*(Polynomial.X^s*S.e)
 have o:aa5 m:=by
  apply sp.add
  intro n _ y
  by_cases g:n=s
  ·rw[g,d];exact⟨6,rfl⟩
  simp[coeff_C_mul,coeff_X_pow,g] at y
 have k:m.coeff 0=0:=by
  rw[show m=h+_ from rfl,coeff_add,coeff_C_mul,coeff_X_pow,if_neg (by omega),w,mul_zero,add_zero]
 have j:S.J=m*S.e+q:=by
  unfold m q
  rw[f.ej]
  linear_combination -CharTwo.add_self_eq_zero (C a*(Polynomial.X^s*S.e))
 by_cases v:S.e.natDegree<=q.natDegree
 ·have u:=bWE o k j v i
  change q.natDegree<=S.e.natDegree+b at x
  omega
 let M:=m+Polynomial.X
 let Q:=q+Polynomial.X*S.e
 have B:Q.natDegree=1+S.e.natDegree:=by
  have A:(Polynomial.X*S.e).natDegree=1+S.e.natDegree:=by rw[natDegree_mul X_ne_zero f.en,natDegree_X]
  unfold Q
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega),A]
 have r:aa5 M:=o.add (u1C (by rw[natDegree_X];decide))
 have t:M.coeff 0=0:=by simp[M,coeff_add,k]
 have c:S.J=M*S.e+Q:=by
  unfold M Q
  rw[j]
  linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*S.e)
 have u:=bWE r t c (by omega) i
 omega
lemma iBL {a:F} {r:ℕ} (f:Frame S 256 8192 h l p)
 (m:h.natDegree=8192) (sp:aa5 h) (D:l.natDegree=128)
 (o:max S.e.natDegree p.natDegree<=72)
 (b:(p+C a*(Polynomial.X^64*S.e)).natDegree=S.e.natDegree+r)
 (d:48<r):abG S 2 256 144 (256*S.e.natDegree) (256*r):=by
 let v:=S.e^256
 let q:=p+C a*(Polynomial.X^64*S.e)
 obtain⟨z,dz⟩:=hWI m sp (a^128)
 have c:(C (z^2)*h^2+C (a^256)*Polynomial.X^16384).natDegree<=8192:=by
  have s:(C z*h+C (a^128)*Polynomial.X^8192)^2=C (z^2)*h^2+C (a^256)*Polynomial.X^16384:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow,<-map_pow,<-map_pow,<-pow_mul,<-pow_mul]
  rw[<-s,natDegree_pow]
  omega
 let g:=C (z^2)*(h^2*v)+S.U
 have A:(C a*(Polynomial.X^64*S.e))^256=C (a^256)*Polynomial.X^16384*v:=by
  unfold v
  rw[mul_pow,mul_pow,map_pow,<-pow_mul,mul_assoc]
 have u:q^256=p^256+C (a^256)*Polynomial.X^16384*v:=by
  rw[<-A,show 256=2^8 by decide]
  exact add_pow_char_pow _ _ 2 _
 have w:S.U=l*v+p^256:=by rw[f.eu,f.len]
 have t:g=(C (z^2)*h^2+C (a^256)*Polynomial.X^16384+l)*v+q^256:=by
  unfold g
  rw[w,u,add_mul,add_mul]
  have B:=CharTwo.add_self_eq_zero (C (a^256)*Polynomial.X^16384*v)
  linear_combination -B
 have k:g.natDegree=256*S.e.natDegree+256*r:=by
  rw[t,natDegree_add_eq_right_of_natDegree_lt]
  ·rw[natDegree_pow,show q.natDegree=S.e.natDegree+r from b,mul_add]
  apply lt_of_le_of_lt (natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_add_le _ _).trans (max_le c (show l.natDegree<=8192 by omega))) le_rfl))
  unfold v
  rw[natDegree_pow,natDegree_pow,show q.natDegree=S.e.natDegree+r from b,mul_add]
  omega
 obtain⟨p1,ph⟩:=f.u4e m (by decide) 72 o
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 rw[f.len] at pu pv
 have j:=p1.pow 2
 rw[one_pow] at j
 have x:GQ S 2 256 144 v:=by simpa only[one_mul] using j.mul pv
 have y:GQ S 2 256 144 g:=by
  apply GQ.add
  ·apply GQ.scale
   exact(ph.pow 2).mul pv
  simpa only[one_mul] using j.mul pu
 exact⟨⟨_,pow_ne_zero 256 f.en,by rw[natDegree_pow],x⟩,
   ⟨g,by intro n;rw[n,natDegree_zero] at k;omega,k,y⟩⟩
lemma epV {d U:ℕ} (u:abG S 0 256 0 d 16384) (v:abG S 2 256 144 d U) (w:abG S 1 0 72 0 8192)
 (A:ahm S 2 0 16 0) (n k b M:ℕ) (R:0<k) (cap:k+b<=1792) (r:b<=n*128)
 (s:∀t:Fin (n+1),0<t.val->k+b<=t.val*U%8192/\t.val*U%8192+k<=8192)
 (P:U<=16384) (O:256<=S.ℓ) (C:72*(d+16384)+8192+1791<(M+1)*256)
 (f:(n*144+72+k)*256<(∑ l:Fin (n+1),(73-l.val)*(2*(if l.val=0 then k+b else k)))):Pb S M:=by
 let W (l:Fin (n+1)):=if l.val=0 then k+b else k
 let I:=Σ l:Fin (n+1),Fin (73-l.val)×Fin 2×Fin (W l)
 let T (z:I):=72*d+((z.2.1.val*2+z.2.2.1.val)*8192+z.1.val*U+z.2.2.2.val)
 have c (z:I):ahm S (2*n+1) (72*256) (n*144+72+k-1) (T z):=by
  obtain⟨l,i,j,x⟩:=z
  have K:=i.isLt
  have g:=x.isLt
  unfold W at g
  have m:=u.mix (72-l.val) ⟨i.val,by omega⟩
  have o:=v.2.pow l.val
  have p:=A.pow (n-l.val)
  have h:=((((m.mul o).mul p).mul (w.mix 1 j)).shift x.val)
  have D:l.val<=72:=by omega
  have e:(72-l.val)*d+l.val*d=72*d:=by rw[<-Nat.add_mul,Nat.sub_add_cancel D]
  simp only[mul_zero,mul_one,zero_add,add_zero,mul_add] at h
  dsimp only[T]
  convert h.raise (c':=n*144+72+k-1) (by split at g<;>omega) using 1<;>omega
 have a (l:Fin (n+1)) (x:Fin (W l)):x.val<k+b:=by
  have h:=x.isLt
  unfold W at h
  split at h<;>omega
 have q (l l':Fin (n+1)) (i i':ℕ) (x:Fin (W l)) (x':Fin (W l')) (E:l.val<l'.val)
   (eq:i*8192+l.val*U+x.val=i'*8192+l'.val*U+x'.val):False:=by
  have g:=a l x
  have y:x'.val<k:=by
   have e:W l'=k:=by unfold W;exact if_neg (by omega)
   exact lt_of_lt_of_eq x'.isLt e
  let t:Fin (n+1):=⟨l'.val-l.val,by omega⟩
  obtain⟨lo,K⟩:=s t (by dsimp[t];omega)
  have Q:t.val*U+l.val*U=l'.val*U:=by rw[<-Nat.add_mul];congr 1;dsimp[t];omega
  have h:=Nat.mod_add_div (t.val*U) 8192
  omega
 apply b0t T c 256 M (by decide) O
 ·rintro⟨l,i,j,x⟩ ⟨l',i',j',x'⟩ eq
  dsimp only[T] at eq
  replace eq:=Nat.add_left_cancel eq
  have D:l=l':=by
   apply Fin.ext
   rcases lt_trichotomy l.val l'.val with E|G|J
   ·exact(q l l' _ _ x x' E eq).elim
   ·exact G
   ·exact(q l' l _ _ x' x J eq.symm).elim
  subst l'
  have g:=a l x
  have y:=a l x'
  have B:i.val*2+j.val=i'.val*2+j'.val:=by omega
  have L:i.val=i'.val:=by omega
  have N:j.val=j'.val:=by omega
  have H:x.val=x'.val:=by omega
  rw[Fin.ext L,Fin.ext N,Fin.ext H]
 ·rintro⟨l,i,j,x⟩
  dsimp only[T]
  have g:=a l x
  have h:=Nat.mul_le_mul_left l.val P
  omega
 ·rw[Nat.sub_add_cancel (by omega:1<=n*144+72+k)]
  simp only[I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact f
lemma iIh {a:F} (f:Frame S 256 8192 h l p) (k:h.natDegree=8192) (sp:aa5 h)
 (o:l.natDegree=128) (s:p.natDegree=S.e.natDegree+64) (n:p.natDegree<=72)
 (m:(p+C a*(Polynomial.X^64*S.e)).natDegree<p.natDegree)
 (D:S.e.natDegree+48<(p+C a*(Polynomial.X^64*S.e)).natDegree):
 Pb S (S.U.natDegree/3):=by
 obtain⟨w,u⟩:=aDU f k 64 72 s (by decide) n
 have E:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^64*S.e)).natDegree by omega)
 have v:abG S 2 256 144 (256*S.e.natDegree) (256*r):=
   iBL f k sp o (by omega) hr (by omega)
 have g:ahm S 1 0 8 0:=by
  refine⟨1,one_ne_zero,natDegree_one,OX S.e,(aev S.e).trans (by omega),?_⟩
  intro R _ _ σ x y nil z A B
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have c:ahm S 2 0 16 0:=g.pow 2
 by_cases j:r=53\/r=63
 ·exact epV u v w c 12 256 1536 _ (by decide) (by decide) (by decide)
   (by rcases j with rfl|rfl<;>decide +kernel) (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 by_cases b:r=56
 ·exact epV u v w c 3 1024 0 _ (by decide) (by decide) (by decide)
   (by rw[b];decide +kernel) (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 have d:∀q:Fin 64,49<=q.val->q.val≠53->q.val≠56->q.val≠63->
   ∀t:Fin (4+1),0<t.val->512+0<=t.val*(256*q.val)%8192/\t.val*(256*q.val)%8192+512<=8192:=by decide +kernel
 exact epV u v w c 4 512 0 _ (by decide) (by decide) (by decide)
   (d ⟨r,by omega⟩ (by dsimp;omega) (by dsimp;omega) b (by dsimp;omega))
   (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
lemma epk {d D:ℕ} (u:abG S 0 256 0 d D)
 (v:abG S 1 0 72 0 8192) (B:ahm S 1 0 39 0)
 (m n k b r M:ℕ) (O:0<k) (cap:k+b<=D) (w:b<=n*33)
 (A:∀t:Fin (n+1),0<t.val->k+b<=t.val*8192%D/\t.val*8192%D+k<=D)
 (C:0<r) (L:r<=S.ℓ) (p:m*(d+D)+n*8192+(k+b-1)<(M+1)*r)
 (j:(n*72+k)*r<(∑ l:Fin (n+1),(m+1)*(if l.val=0 then k+b else k))):Pb S M:=by
 let W (l:Fin (n+1)):=if l.val=0 then k+b else k
 let I:=Σ l:Fin (n+1),Fin (m+1)×Fin (W l)
 let T (z:I):=m*d+(z.2.1.val*D+z.1.val*8192+z.2.2.val)
 have g (z:I):ahm S n (m*256) (n*72+k-1) (T z):=by
  obtain⟨l,i,x⟩:=z
  have o:=x.isLt
  unfold W at o
  have h:=((((u.mix m i).mul (v.2.pow l.val)).mul (B.pow (n-l.val))).shift x.val)
  simp only[mul_zero,mul_one,zero_add,add_zero] at h
  dsimp only[T]
  convert h.raise (c':=n*72+k-1) (by split at o<;>omega) using 1<;>omega
 have c (l:Fin (n+1)) (x:Fin (W l)):x.val<k+b:=by
  have h:=x.isLt
  unfold W at h
  split at h<;>omega
 have s (l l':Fin (n+1)) (i i':ℕ) (x:Fin (W l)) (x':Fin (W l')) (E:l.val<l'.val)
   (eq:i*D+l.val*8192+x.val=i'*D+l'.val*8192+x'.val):False:=by
  have o:=c l x
  have q:x'.val<k:=by
   have e:W l'=k:=by unfold W;exact if_neg (by omega)
   exact lt_of_lt_of_eq x'.isLt e
  let t:Fin (n+1):=⟨l'.val-l.val,by omega⟩
  obtain⟨lo,hi⟩:=A t (by dsimp[t];omega)
  have f:i*D+x.val=i'*D+(t.val*8192+x'.val):=by dsimp[t];omega
  have K:=congrArg (fun a:ℕ=>a%D) f
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (o.trans_le cap),Nat.add_mod,
    Nat.mod_eq_of_lt (by omega:x'.val<D),
    Nat.mod_eq_of_lt (by omega:t.val*8192%D+x'.val<D)] at K
  omega
 apply b0t T g r M C L
 ·rintro⟨l,i,x⟩ ⟨l',i',x'⟩ eq
  dsimp only[T] at eq
  replace eq:=Nat.add_left_cancel eq
  have N:l=l':=by
   apply Fin.ext
   rcases lt_trichotomy l.val l'.val with E|G|H
   ·exact(s l l' _ _ x x' E eq).elim
   ·exact G
   ·exact(s l' l _ _ x' x H eq.symm).elim
  subst l'
  have o:=(c l x).trans_le cap
  have q:=(c l x').trans_le cap
  have f:i.val*D+x.val=i'.val*D+x'.val:=by omega
  have y:=congrArg (fun a:ℕ=>a%D) f
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt o,Nat.mod_eq_of_lt q] at y
  rw[y] at f
  have J:=Nat.eq_of_mul_eq_mul_right (show 0<D by omega) (Nat.add_right_cancel f)
  rw[Fin.ext J,Fin.ext y]
 ·rintro⟨l,i,x⟩
  dsimp only[T]
  have o:=c l x
  have h:=Nat.mul_le_mul_right D (show i.val<=m by omega)
  rw[Nat.mul_add] at p
  omega
 ·rw[Nat.sub_add_cancel (by omega:1<=n*72+k)]
  simp only[I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact j
lemma fGM {J e m p:F[X]} (h:aa5 m) (d:m.coeff 0=0) (c:J=m*e+p)
 (s j:ℕ) (b:s=2^j) (a:F):
 aa5 (m+C a*Polynomial.X^s)/\(m+C a*Polynomial.X^s).coeff 0=0 /\
 J=(m+C a*Polynomial.X^s)*e+(p+C a*(Polynomial.X^s*e)):=by
 have k:s≠0:=by rw[b];exact pow_ne_zero _ (by decide)
 refine⟨?_,?_,?_⟩
 ·apply h.add
  intro n _ f
  by_cases g:n=s
  ·exact⟨j,g.trans b⟩
  simp[coeff_C_mul,coeff_X_pow,g] at f
 ·rw[coeff_add,coeff_C_mul,coeff_X_pow,if_neg (Ne.symm k),d,mul_zero,add_zero]
 ·rw[c]
  linear_combination -CharTwo.add_self_eq_zero (C a*(Polynomial.X^s*e))
lemma fI1 {J e m q:F[X]} (r:e≠0) (k:aa5 m) (f:m.coeff 0=0)
 (a:J=m*e+q) (x:q.natDegree<=e.natDegree+15) (i:ℕ):
 (Ny i J e).natDegree<=2*e.natDegree+14:=by
 by_cases v:e.natDegree<=q.natDegree
 ·by_cases d:q.natDegree<=e.natDegree+14
  ·have s:=bWE k f a v i
   omega
  have c:∀n:ℕ,(m^4).coeff n≠0->∃j,n=2^j:=by
   intro n l
   by_cases y:n=0
   ·subst n
    obtain⟨u,hu,h⟩:=uiL m 2 0 l
    rw[show u=0 by norm_num at hu;omega,f] at h
    contradiction
   exact(k.ad4 2) n (by omega) l
  have t:2*2^0+4*(2^0*e.natDegree)<=(q^4).natDegree:=by rw[natDegree_pow];omega
  have g:J^4=m^4*e^4+q^4:=by
   rw[a,show 4=2^2 by decide,add_pow_char_pow _ _ 2,mul_pow]
  have h:=fyj _ J e _ 0 i (2*2^0) (by decide) c g t
  rw[natDegree_pow] at h
  omega
 let M:=m+Polynomial.X
 let Q:=q+Polynomial.X*e
 have z:Q.natDegree=1+e.natDegree:=by
  have w:(Polynomial.X*e).natDegree=1+e.natDegree:=by rw[natDegree_mul X_ne_zero r,natDegree_X]
  unfold Q
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega),w]
 have o:aa5 M:=k.add (u1C (by rw[natDegree_X];decide))
 have p:M.coeff 0=0:=by simp[M,coeff_add,f]
 have b:J=M*e+Q:=by
  unfold M Q
  rw[a]
  linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*e)
 have s:=bWE o p b (by omega) i
 omega
lemma ijz {a:F} (f:Frame S 256 8192 h l p) (sp:aa5 h) (d:h.coeff 0=0)
 (g:(p+C a*(Polynomial.X^32*S.e)).natDegree<=S.e.natDegree+16)
 (i:ℕ):(Ny i S.J S.e).natDegree<=2*S.e.natDegree+14:=by
 obtain⟨ms,mz,eq⟩:=fGM sp d f.ej 32 5 rfl a
 obtain j|c:=lt_or_eq_of_le g
 ·exact fI1 f.en ms mz eq (by omega) i
 obtain⟨b,t⟩:=btP f.en c (by decide)
 obtain⟨ns,nz,eq'⟩:=fGM ms mz eq 16 4 rfl b
 exact fI1 f.en ns nz eq' (by omega) i
lemma drop7x81x79 {J e m q:F[X]} (r:e≠0) (k:aa5 m) (f:m.coeff 0=0)
 (a:J=m*e+q) (x:q.natDegree<=e.natDegree+7) (i:ℕ):
 (Ny i J e).natDegree<=2*e.natDegree+6:=by
 by_cases v:e.natDegree<=q.natDegree
 ·by_cases d:q.natDegree<=e.natDegree+6
  ·have s:=bWE k f a v i
   omega
  have c:∀n:ℕ,(m^4).coeff n≠0->∃j,n=2^j:=by
   intro n l
   by_cases y:n=0
   ·subst n
    obtain⟨u,hu,h⟩:=uiL m 2 0 l
    rw[show u=0 by norm_num at hu;omega,f] at h
    contradiction
   exact(k.ad4 2) n (by omega) l
  have t:2*2^0+4*(2^0*e.natDegree)<=(q^4).natDegree:=by rw[natDegree_pow];omega
  have g:J^4=m^4*e^4+q^4:=by
   rw[a,show 4=2^2 by decide,add_pow_char_pow _ _ 2,mul_pow]
  have h:=fyj _ J e _ 0 i (2*2^0) (by decide) c g t
  rw[natDegree_pow] at h
  omega
 let M:=m+Polynomial.X
 let Q:=q+Polynomial.X*e
 have z:Q.natDegree=1+e.natDegree:=by
  have w:(Polynomial.X*e).natDegree=1+e.natDegree:=by rw[natDegree_mul X_ne_zero r,natDegree_X]
  unfold Q
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega),w]
 have o:aa5 M:=k.add (u1C (by rw[natDegree_X];decide))
 have p:M.coeff 0=0:=by simp[M,coeff_add,f]
 have b:J=M*e+Q:=by
  unfold M Q
  rw[a]
  linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*e)
 have s:=bWE o p b (by omega) i
 omega
lemma cash2560x81x79 {a:F} (f:Frame S 256 8192 h l p) (sp:aa5 h) (d:h.coeff 0=0)
 (g:(p+C a*(Polynomial.X^16*S.e)).natDegree<=S.e.natDegree+8)
 (i:ℕ):(Ny i S.J S.e).natDegree<=2*S.e.natDegree+6:=by
 obtain⟨ms,mz,eq⟩:=fGM sp d f.ej 16 4 rfl a
 obtain j|c:=lt_or_eq_of_le g
 ·exact drop7x81x79 f.en ms mz eq (by omega) i
 obtain⟨b,t⟩:=btP f.en c (by decide)
 obtain⟨ns,nz,eq'⟩:=fGM ms mz eq 8 3 rfl b
 exact drop7x81x79 f.en ns nz eq' (by omega) i
lemma dvg {d U:ℕ} (u:abG S 0 256 0 d 8192) (v:abG S 1 256 70 d U)
 (s:ahm S 1 0 70 0)
 (n k M j q:ℕ) (t:8192=2^j*(k+1)) (E:U=q*(k+1)) (r:Odd q) (w:n<2^j)
 (G:U<=8192) (D:256<=S.ℓ) (y:88*(d+8192)+k<(M+1)*256)
 (c:(n*70+k+1)*256<(∑ l:Fin (n+1),(89-l.val)*(k+1))):Pb S M:=by
 let I:=Σ l:Fin (n+1),Fin (89-l.val)×Fin (k+1)
 let T (z:I):=88*d+(z.2.1.val*8192+z.1.val*U+z.2.2.val)
 have a (z:I):ahm S n (88*256) (n*70+k) (T z):=by
  obtain⟨l,i,x⟩:=z
  have g:=u.mix (88-l.val) ⟨i.val,by omega⟩
  have m:=v.2.pow l.val
  have o:=s.pow (n-l.val)
  have h:=(((g.mul m).mul o).shift x.val)
  have A:l.val<=88:=by have J:=i.isLt;omega
  have e:(88-l.val)*d+l.val*d=88*d:=by rw[<-Nat.add_mul,Nat.sub_add_cancel A]
  simp only[mul_zero,mul_one,zero_add,add_zero,mul_add] at h
  dsimp only[T]
  convert h.raise (c':=n*70+k) (by omega) using 1<;>omega
 apply b0t T a 256 M (by decide) D
 ·rintro⟨l,i,x⟩ ⟨l',i',x'⟩ eq
  dsimp only[T] at eq
  replace eq:=Nat.add_left_cancel eq
  rw[t,E,<-mul_assoc,<-mul_assoc,<-mul_assoc,<-mul_assoc,<-add_mul,<-add_mul] at eq
  have p:=congrArg (fun b:ℕ=>b%(k+1)) eq
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at p
  rw[p] at eq
  replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<k+1 by omega) (Nat.add_right_cancel eq)
  have f:l.val*q ≡ l'.val*q [MOD 2^j]:=by
   have e:=congrArg (fun b:ℕ=>b%(2^j)) eq
   rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at e
   exact e
  have C:=Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
    ((Nat.coprime_two_left.mpr r).pow_left j) f) (by omega) (by omega)
  have H:l=l':=Fin.ext C
  subst l'
  have B:=Nat.eq_of_mul_eq_mul_right (by positivity:0<2^j) (Nat.add_right_cancel eq)
  rw[Fin.ext B,Fin.ext p]
 ·rintro⟨l,i,x⟩
  dsimp only[T]
  have h:=Nat.mul_le_mul_left l.val G
  omega
 ·simp only[I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact c
lemma iHm {a:F} (f:Frame S 256 8192 h l p) (d:h.natDegree=8192) (sp:aa5 h)
 (n:l.natDegree=128) (o:p.natDegree=S.e.natDegree+32) (k:p.natDegree<=70)
 (j:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)
 (s:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Pb S ((88*S.U.natDegree+2047)/256):=by
 obtain⟨_,u⟩:=aDU f d 32 70 o (by decide) k
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:abG S 1 256 70 (256*S.e.natDegree) (256*r):=
   bxN (b:=0) f d sp n (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 obtain⟨p1,_⟩:=f.u4e d (by decide) 70 (by omega)
 have c:ahm S 1 0 70 0:=⟨1,one_ne_zero,natDegree_one,p1⟩
 by_cases g:¬2∣r
 ·exact dvg u v c 18 255 _ 5 r rfl (by omega) (by use r/2;omega) (by decide)
    (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 by_cases q:¬4∣r
 ·exact dvg u v c 6 511 _ 4 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 by_cases m:¬8∣r
 ·exact dvg u v c 3 1023 _ 3 (r/4) rfl (by omega) (by use r/8;omega) (by decide)
    (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
 exact dvg u v c 3 2047 _ 2 3 rfl (by omega) (by decide) (by decide)
    (by omega) (by rw[f.len]) (by omega) (by decide +kernel)
lemma iX0 {a:F} (f:Frame S 256 8192 h l p) (c:h.natDegree=8192) (sp:aa5 h)
 (m:l.natDegree=128) (n:p.natDegree=S.e.natDegree+32) (j:p.natDegree<=63)
 (d:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)
 (q:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Pb S ((37*S.U.natDegree+1000)/100):=by
 obtain⟨_,u⟩:=aDU f c 32 63 n (by decide) j
 have s:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:abG S 1 256 63 (256*S.e.natDegree) (256*r):=
   bxN (b:=0) f c sp m (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact ad1 u v 75 15 255 256 _ 5 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases o:¬4∣r
 ·exact ad1 u v 75 15 511 256 _ 4 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases k:¬8∣r
 ·exact ad1 u v 75 7 1023 256 _ 3 (r/4) rfl (by omega) (by use r/8;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 exact ad1 u v 75 3 2047 256 _ 2 3 rfl (by omega) (by decide) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
lemma f2D {a:F} (f:Frame S 256 8192 h l p) (c:h.natDegree=8192) (sp:aa5 h)
 (k:l.natDegree=128) (m:p.natDegree=S.e.natDegree+16) (j:p.natDegree<=63)
 (d:(p+C a*(Polynomial.X^16*S.e)).natDegree<p.natDegree)
 (o:S.e.natDegree+8<(p+C a*(Polynomial.X^16*S.e)).natDegree)
 (q:(p+C a*(Polynomial.X^16*S.e)).natDegree≠S.e.natDegree+12):
 Pb S ((37*S.U.natDegree+1000)/100):=by
 obtain⟨_,u⟩:=aDU f c 16 63 m (by decide) j
 have s:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^16*S.e)).natDegree by omega)
 have v:abG S 1 512 63 (512*S.e.natDegree) (512*r):=
   bxN (b:=1) f c sp k (by decide) (Or.inr rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact ad1 u v 75 7 511 256 _ 3 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases n:4∣r
 ·omega
 exact ad1 u v 75 3 1023 256 _ 2 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
end
def fUG (z y m d:ℤ):Prop:=
 y<=5376\/16384<=y\/(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y)\/(y=4*z+8192/\4096<=d)\/(y=4*z+4096/\2048<=d)\/(y=4*z+4096/\1024<=d/\4*m<=7600+y)\/(y=4*z+12288/\16*m<=69631+y)\/(y<=6912/\4*z+2048<=y)
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
lemma iqZ (η:BF64 →+* F) (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (x:y=S.U.natDegree)
 (bound:∀M:ℕ,Pb S M->m<=(M:ℤ))
 (h:∀k:ℤ,(k=1024\/k=2048\/k=4096)\/k=4608∨k=2560->4*z+k<=y->
   (∀i,256*((Ny i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 (y<=4*z+8191\/4*z+8193<=y\/19712<=y\/4608<=d\/256*m<=84*y+1023):=by
 have w:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have o:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 have t:(linear η Ih).natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
 have n:=ueW η FY
 have s:(linear η FY).coeff 0=0:=by
  by_contra v
  obtain⟨j,hj⟩:=usv η FY 0 v
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 by_cases b:y<=4*z+8191
 ·exact Or.inl b
 right
 by_cases c:4*z+8193<=y
 ·exact Or.inl c
 right
 by_cases g:19712<=y
 ·exact Or.inl g
 right
 have l:p.natDegree=S.e.natDegree+32:=by omega
 obtain⟨a,tail⟩:=btP f.en l (by decide)
 obtain u|r:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
 ·left
  apply h 4608 (Or.inr (.inl rfl)) (by omega)
  intro i
  have q:=ijz f n s u i
  omega
 right
 have q:=bound _ (iup f o n t l (by omega) tail r)
 omega
lemma iAq (η:BF64 →+* F) (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (O:y=S.U.natDegree)
 (bound:∀M:ℕ,Pb S M->m<=(M:ℤ))
 (n:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((Ny i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 (y<=4*z+16383\/18688<=y\/4096<=d\/3*m<=y):=by
 have N:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have o:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 have D:(linear η Ih).natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
 have s:=ueW η FY
 have B:(linear η FY).coeff 0=0:=by
  by_contra G
  obtain⟨j,hj⟩:=usv η FY 0 G
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 by_cases b:y<=4*z+16383
 ·exact Or.inl b
 right
 by_cases l:18688<=y
 ·exact Or.inl l
 right
 by_cases r:4*z+16385<=y
 ·right
  obtain⟨g,pd⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=p.natDegree by omega)
  have h:ahm S 1 0 39 0:=by
   refine⟨1,one_ne_zero,natDegree_one,OX S.e,(aev S.e).trans (by omega),?_⟩
   intro R _ _ σ x y nil I K L
   rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
  obtain⟨v,u⟩:=aDU f o g 72 pd (by omega) (by omega)
  suffices Pb S (S.U.natDegree/3) by have H:=bound _ this;omega
  by_cases e:g=65
  ·subst g
   exact epk u v h 72 16 256 528 253 _ (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by rw[f.len];decide) (by omega) (by decide +kernel)
  have c:∀q:Fin 73,66<=q.val->
    ∀t:Fin (4+1),0<t.val->512+0<=t.val*8192%(256*q.val)/\t.val*8192%(256*q.val)+512<=256*q.val:=by decide +kernel
  exact epk u v h 48 4 512 0 156 _ (by decide) (by omega) (by decide)
    (c ⟨g,by omega⟩ (by dsimp;omega))
    (by decide) (by rw[f.len];decide) (by omega) (by decide +kernel)
 have pd:p.natDegree=S.e.natDegree+64:=by omega
 obtain⟨a,tail⟩:=btP f.en pd (by decide)
 obtain E|A:=le_or_gt (p+C a*(Polynomial.X^64*S.e)).natDegree (S.e.natDegree+48)
 ·left
  apply n 4096 (Or.inr (Or.inr rfl)) (by omega)
  intro i
  have w:=iPE f s B rfl (by decide) E i
  omega
 right
 have w:=bound _ (iIh f o s D pd (by omega) tail A)
 omega
lemma imc (η:BF64 →+* F) (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (z y m:ℤ) (ze:z=64*S.e.natDegree) (x:y=S.U.natDegree)
 (bound:∀M:ℕ,Pb S M->m<=(M:ℤ)):
 (4*z+4096<=y\/12800<=y\/y<=6144\/5*m<=7000+y):=by
 by_cases h:4*z+4096<=y
 ·exact .inl h
 right
 by_cases b:12800<=y
 ·exact .inl b
 right
 by_cases n:y<=6144
 ·exact .inl n
 right
 have w:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have a:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 suffices Pb S ((7000+S.U.natDegree)/5) by have t:=bound _ this;omega
 obtain le|k:=le_or_gt p.natDegree S.e.natDegree
 ·exact iIb f a le (iOy η) 2205 30 (by omega) (by decide) (by decide) (by omega) (by omega)
 obtain⟨s,pd⟩:=Nat.exists_eq_add_of_le k.le
 have d:s<16:=by omega
 have top:p.natDegree<=49:=by omega
 obtain⟨u,v⟩:=aDU f a s 49 pd (by omega) top
 by_cases g:¬2∣s
 ·exact ad1 u v 12 31 255 126 _ 5 s rfl (by omega) (by use s/2;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases r:¬4∣s
 ·exact ad1 u v 11 15 511 93 _ 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases j:¬8∣s
 ·exact ad1 u v 12 7 1023 66 _ 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have o:s=8:=by omega
 subst s
 by_cases q:p.natDegree<=26
 ·obtain⟨u,v⟩:=aDU f a 8 26 pd (by decide) q
  exact ad1 u v 10 3 2047 39 _ 2 1 rfl rfl (by decide) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases l:p.natDegree<=32
 ·obtain⟨u,v⟩:=aDU f a 8 32 pd (by decide) l
  exact ad1 u v 10 3 2047 38 _ 2 1 rfl rfl (by decide) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases c:p.natDegree<=48
 ·obtain⟨u,v⟩:=aDU f a 8 48 pd (by decide) c
  exact ad1 u v 9 3 2047 33 _ 2 1 rfl rfl (by decide) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 exact ad1 u v 15 3 2047 47 _ 2 1 rfl rfl (by decide) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
lemma is2 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (z y m:ℤ) (ze:z=64*S.e.natDegree) (A:y=S.U.natDegree)
 (bound:∀M:ℕ,Pb S M->m<=(M:ℤ)):
 (y<=4*z+4096\/4*z+8192<=y\/10753<=y\/100*m<=39*y):=by
 by_cases a:y<=4*z+4096
 ·exact .inl a
 right
 by_cases b:4*z+8192<=y
 ·exact .inl b
 right
 by_cases c:10753<=y
 ·exact .inl c
 right
 have w:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have h:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 suffices Pb S ((39*S.U.natDegree)/100) by have k:=bound _ this;omega
 obtain⟨s,pd⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=p.natDegree by omega)
 have t:17<=s/\s<=31:=by omega
 have top:p.natDegree<=42:=by omega
 obtain⟨u,v⟩:=aDU f h s 42 pd (by omega) top
 by_cases g:¬2∣s
 ·exact ad1 u v 9 31 255 129 _ 5 s rfl (by omega) (by use s/2;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases n:¬4∣s
 ·exact ad1 u v 9 15 511 92 _ 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases j:¬8∣s
 ·exact ad1 u v 8 7 1023 54 _ 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have l:s=24:=by omega
 subst s
 have d:ahm S 1 0 39 0:=by
  refine⟨1,one_ne_zero,natDegree_one,OX S.e,(aev S.e).trans (by omega),?_⟩
  intro R _ _ σ x y nil o q r
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 obtain⟨v,u⟩:=aDU f h 24 72 pd (by decide) (by omega)
 exact epk u v d 82 2 2048 0 232 _ (by decide) (by decide) (by decide)
   (by decide +kernel) (by decide) (by rw[f.len];decide) (by omega) (by decide +kernel)
lemma idJ (η:BF64 →+* F) (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Pb S M->m<=(M:ℤ))
 (K:∀k:ℤ,k=2560->4*z+k<=y->
   (∀i,256*((Ny i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 (y<=4*z+4095\/4*z+4097<=y\/18688<=y\/y<=9215\/2560<=d\/3*m+256<=y):=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have B:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 have O:(linear η Ih).natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
 have N:=ueW η FY
 have W:(linear η FY).coeff 0=0:=by
  by_contra ne
  obtain⟨j,hj⟩:=usv η FY 0 ne
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 by_cases s:y<=4*z+4095
 ·exact Or.inl s
 right
 by_cases A:4*z+4097<=y
 ·exact Or.inl A
 right
 by_cases D:18688<=y
 ·exact Or.inl D
 right
 by_cases L:y<=9215
 ·exact Or.inl L
 right
 have I:p.natDegree=S.e.natDegree+16:=by omega
 obtain⟨a,tail⟩:=btP f.en I (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+8)
 ·left
  apply K 2560 rfl (by omega)
  intro i
  have hh:=cash2560x81x79 f N W lo i
  omega
 right
 suffices Pb S ((S.U.natDegree-256)/3) by have wa:=bound _ this;omega
 by_cases E:(p+C a*(Polynomial.X^16*S.e)).natDegree=S.e.natDegree+12
 ·have q (c n r:ℕ) (cc:p.natDegree<=c) (rp:0<r) (rl:r<=S.ℓ)
    (h:n*8192+(256*S.e.natDegree+4096)+(512*S.e.natDegree+6144)+2047<((S.U.natDegree-256)/3+1)*r)
    (k:(n*c+c+2048)*r<(n+1)*2*2*2048):Pb S ((S.U.natDegree-256)/3):=by
   obtain⟨u,v⟩:=aDU f B 16 c I (by decide) cc
   have w:abG S 1 512 c (512*S.e.natDegree) (512*12):=
    bxN (b:=1) f B N O (by decide) (Or.inr rfl) _ _ (by omega) E (by decide)
   have o:Function.Injective (fun t:Fin (n+1)×Fin (1+1)×Fin (1+1)×Fin (2047+1) =>
     t.1.val*8192+t.2.1.val*(256*16)+t.2.2.1.val*(512*12)+t.2.2.2.val):=by
    rintro⟨i,j,l,x⟩ ⟨i',j',l',x'⟩ eq
    change i.val*(4*2048)+j.val*(2*2048)+l.val*(3*2048)+x.val=
       i'.val*(4*2048)+j'.val*(2*2048)+l'.val*(3*2048)+x'.val at eq
    simp only[<-mul_assoc,<-add_mul] at eq
    have G:=congrArg (fun b:ℕ=>b%2048) eq
    rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at G
    rw[G] at eq
    replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<2048 by decide) (Nat.add_right_cancel eq)
    have R:l.val=l'.val:=by
     have V:l.val=0\/l.val=1:=by omega
     have H:l'.val=0\/l'.val=1:=by omega
     rcases V with h|h<;>rcases H with T|T<;>omega
    have Q:j.val=j'.val:=by omega
    have P:i.val=i'.val:=by omega
    rw[Fin.ext P,Fin.ext Q,Fin.ext R,Fin.ext G]
   exact FU u v w n 1 1 2047 r _ rp rl o (by simpa using h) (by simpa [Nat.add_assoc] using k)
  by_cases LL:p.natDegree<=36
  ·exact q 36 9 34 LL (by decide) (by rw[f.len];decide) (by omega) (by decide)
  by_cases L:p.natDegree<=40
  ·exact q 40 10 36 L (by decide) (by rw[f.len];decide) (by omega) (by decide)
  by_cases L1:p.natDegree<=54
  ·exact q 54 8 29 L1 (by decide) (by rw[f.len];decide) (by omega) (by decide)
  exact q 72 8 27 (by omega) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have cc:p.natDegree<=72:=by omega
 obtain⟨_,u⟩:=aDU f B 16 72 I (by decide) cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^16*S.e)).natDegree by omega)
 have v:abG S 1 512 72 (512*S.e.natDegree) (512*r):=
   bxN (b:=1) f B N O (by decide) (Or.inr rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact ad1 u v 65 7 511 256 _ 3 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases ev:4∣r
 ·omega
 have run (m c:ℕ) (d0:p.natDegree<=c)
    (cap:(3*c+1024)*256<(m+1)*4*1024)
    (cost:m*(256*S.e.natDegree+4096)+3*(512*S.e.natDegree+512*r)+1023<((S.U.natDegree-256)/3+1)*256):
     Pb S ((S.U.natDegree-256)/3):=by
  have v0:abG S 1 512 c (512*S.e.natDegree) (512*r):=
    bxN (b:=1) f B N O (by decide) (Or.inr rfl) _ _ (by omega) hr (by norm_num;omega)
  exact ad1 u v0 m 3 1023 256 _ 2 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) cost (by simpa [Nat.add_assoc] using cap)
 by_cases b:p.natDegree<=53
 ·exact run 74 53 b (by decide) (by omega)
 by_cases b0:p.natDegree<=64
 ·exact run 76 64 b0 (by decide) (by omega)
 exact run 77 72 cc (by decide) (by omega)
lemma iHb (η:BF64 →+* F) (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (x:y=S.U.natDegree)
 (bound:∀M:ℕ,Pb S M->m<=(M:ℤ))
 (h:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((Ny i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 (y<=4*z+8191\/4*z+8193<=y\/18176<=y\/4096<=d\/256*m<=88*y+2047):=by
 have w:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have o:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 have t:(linear η Ih).natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
 have n:=ueW η FY
 have s:(linear η FY).coeff 0=0:=by
  by_contra v
  obtain⟨j,hj⟩:=usv η FY 0 v
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 by_cases b:y<=4*z+8191
 ·exact Or.inl b
 right
 by_cases c:4*z+8193<=y
 ·exact Or.inl c
 right
 by_cases g:18176<=y
 ·exact Or.inl g
 right
 have l:p.natDegree=S.e.natDegree+32:=by omega
 obtain⟨a,tail⟩:=btP f.en l (by decide)
 obtain u|r:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
 ·left
  apply h 4096 (Or.inr (Or.inr rfl)) (by omega)
  intro i
  have q:=bWB f n s (Or.inr rfl) (by decide) u i
  omega
 right
 have q:=bound _ (iHm f o n t l (by omega) tail r)
 omega
lemma jap (η:BF64 →+* F) (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (V:y=S.U.natDegree)
 (bound:∀M:ℕ,Pb S M->m<=(M:ℤ))
 (r:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((Ny i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 fUG z y m d:=by
 have T:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have l:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 have w:(linear η Ih).natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
 have q:=ueW η FY
 have H:(linear η FY).coeff 0=0:=by
  by_contra I
  obtain⟨j,hj⟩:=usv η FY 0 I
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 unfold fUG
 by_cases yu:y<=5376
 ·left;assumption
 right
 by_cases W:16384<=y
 ·left;assumption
 right
 have o (h:Pb S ((37*S.U.natDegree+1000)/100)):(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y):=by
  have g:=bound _ h
  omega
 obtain le|Q:=le_or_gt p.natDegree S.e.natDegree
 ·by_cases t:y<=9344
  ·obtain⟨a,b⟩:=f.u4e l (by decide) 36 (by omega)
   have P:(linear η FY)≠0:=by intro eq;rw[eq,natDegree_zero] at l;omega
   have u:abG S 1 0 36 0 8192:=⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨_,P,l,b⟩⟩
   have v:abG S 0 256 0 (256*S.e.natDegree) 128:=(f.ae1 rfl (c:=72) (by omega) (by omega)).2
   have g:=bound _ (ad1 u v 9 63 127 181 ((4*S.U.natDegree+1500)/10) 6 1 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inl ⟨t,by omega⟩
  have g:=bound _ (fO3 f l le (cxK η) 1386 11 (B:=(17770+3*S.U.natDegree)/11) (by omega) (by decide) (by decide) (by omega) (by omega))
  exact .inr (.inl ⟨by omega,by omega⟩)
 obtain⟨s,pd⟩:=Nat.exists_eq_add_of_le Q.le
 have K:S.U.natDegree=256*p.natDegree:=by omega
 by_cases I:¬16∣s
 ·by_cases t:y<=9344
  ·obtain⟨u,v⟩:=aDU f l s 36 pd (by omega) (by omega)
   by_cases A:¬2∣s
   ·have g:=bound _ (ad1 u v 10 31 255 146 ((4*S.U.natDegree+1500)/10) 5 (s/1) rfl (by omega) (by use s/2;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨t,by omega⟩
   by_cases D:¬4∣s
   ·have g:=bound _ (ad1 u v 10 15 511 103 ((4*S.U.natDegree+1500)/10) 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨t,by omega⟩
   by_cases E:¬8∣s
   ·have g:=bound _ (ad1 u v 10 7 1023 65 ((4*S.U.natDegree+1500)/10) 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨t,by omega⟩
   by_cases x:y<=6912
   ·exact .inr (.inr (.inr (.inr (.inr (.inr ⟨x,by omega⟩)))))
   have g:=bound _ (ad1 u v 11 3 2047 40 ((4*S.U.natDegree+1500)/10) 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inl ⟨t,by omega⟩
  obtain⟨u,v⟩:=aDU f l s 63 pd (by omega) (by omega)
  by_cases A:¬2∣s
  ·have g:=bound _ (ad1 u v 12 31 255 105 ((17770+3*S.U.natDegree)/11) 5 (s/1) rfl (by omega) (by use s/2;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  by_cases D:¬4∣s
  ·have g:=bound _ (ad1 u v 11 15 511 81 ((17770+3*S.U.natDegree)/11) 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  by_cases E:¬8∣s
  ·have g:=bound _ (ad1 u v 11 7 1023 57 ((17770+3*S.U.natDegree)/11) 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  have g:=bound _ (ad1 u v 9 3 2047 31 ((17770+3*S.U.natDegree)/11) 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
  exact .inr (.inl ⟨by omega,by omega⟩)
 by_cases eq:s=32
 ·subst s
  obtain⟨a,tail⟩:=btP f.en pd (by decide)
  obtain x|G:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
  ·refine Or.inr (Or.inr (Or.inl ⟨by omega,r 4096 (Or.inr (Or.inr rfl)) (by omega) ?_⟩))
   intro i
   have g:=bWB f q H (Or.inr rfl) (by decide) x i
   omega
  exact(o (iX0 f l q w pd (by omega) tail G)).imp_right Or.inl
 by_cases e:s=16
 ·subst s
  obtain⟨a,tail⟩:=btP f.en pd (by decide)
  obtain x|G:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+8)
  ·refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,r 2048 (Or.inr (Or.inl rfl)) (by omega) ?_⟩)))
   intro i
   have g:=bWB f q H (Or.inl rfl) (by decide) x i
   omega
  by_cases n:(p+C a*(Polynomial.X^16*S.e)).natDegree=S.e.natDegree+12
  ·have L:1024<=d:=by
    refine r 1024 (Or.inl rfl) (by omega) ?_
    intro i
    have g:=bWB f q H (Or.inl rfl) (by decide) (le_of_eq n) i
    omega
   refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,L,?_⟩))))
   by_cases N:p.natDegree<=36
   ·obtain⟨u,_⟩:=aDU f l 16 36 pd (by decide) (by omega)
    have v:abG S 1 512 36 (512*S.e.natDegree) (512*12):=
     bxN (b:=1) f l q w (by decide) (Or.inr rfl) _ _ (by omega) n (by decide)
    have g:=bound _ (ad1 u v 17 3 2047 53 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    omega
   by_cases O:p.natDegree<=46
   ·obtain⟨u,_⟩:=aDU f l 16 46 pd (by decide) (by omega)
    have v:abG S 1 512 46 (512*S.e.natDegree) (512*12):=
     bxN (b:=1) f l q w (by decide) (Or.inr rfl) _ _ (by omega) n (by decide)
    have g:=bound _ (ad1 u v 21 3 2047 57 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    omega
   obtain⟨u,_⟩:=aDU f l 16 63 pd (by decide) (by omega)
   have v:abG S 1 512 63 (512*S.e.natDegree) (512*12):=
    bxN (b:=1) f l q w (by decide) (Or.inr rfl) _ _ (by omega) n (by decide)
   have g:=bound _ (ad1 u v 18 3 2047 46 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   omega
  exact(o (f2D f l q w pd (by omega) tail G n)).imp_right Or.inl
 have R:s=48:=by omega
 obtain⟨u,v⟩:=aDU f l s 63 pd (by omega) (by omega)
 have g:=bound _ (ad1 u v 8 1 4095 16 ((69631+S.U.natDegree)/16) 1 3 rfl (by omega) (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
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
lemma i8A (f:ℕ->ℤ) (y z:ℤ) (e:0<=y-4*z)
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
lemma iqg (η:BF64 →+* F) (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (W:y=S.U.natDegree)
 (bound:∀M:ℕ,Pb S M->m<=(M:ℤ))
 (q:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((Ny i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 (y<=4*z+4095\/4*z+4097<=y\/9216<=y\/2048<=d\/100*m<=37*y+1000\/(1024<=d/\37*m<=81919+3*y)):=by
 have V:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have B:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 have I:(linear η Ih).natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
 have r:=ueW η FY
 have H:(linear η FY).coeff 0=0:=by
  by_contra T
  obtain⟨j,hj⟩:=usv η FY 0 T
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 by_cases n:y<=4*z+4095
 ·exact Or.inl n
 right
 by_cases o:4*z+4097<=y
 ·exact Or.inl o
 right
 by_cases s:9216<=y
 ·exact Or.inl s
 right
 have G:p.natDegree=S.e.natDegree+16:=by omega
 obtain⟨a,tail⟩:=btP f.en G (by decide)
 obtain R|P:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+8)
 ·left
  apply q 2048 (Or.inr (Or.inl rfl)) (by omega)
  intro i
  have D:=bWB f r H (Or.inl rfl) (by decide) R i
  omega
 right
 by_cases g:(p+C a*(Polynomial.X^16*S.e)).natDegree=S.e.natDegree+12
 ·right
  constructor
  ·apply q 1024 (Or.inl rfl) (by omega)
   intro i
   have D:=bWB f r H (Or.inl rfl) (by decide) (le_of_eq g) i
   omega
  obtain⟨u,v⟩:=aDU f B 16 35 G (by decide) (by omega)
  have w:abG S 1 512 35 (512*S.e.natDegree) (512*12):=
   bxN (b:=1) f B r I (by decide) (Or.inr rfl) _ _ (by omega) g (by decide)
  have c:Function.Injective (fun t:Fin (10+1)×Fin (1+1)×Fin (1+1)×Fin (2047+1) =>
    t.1.val*8192+t.2.1.val*(256*16)+t.2.2.1.val*(512*12)+t.2.2.2.val):=by
   rintro⟨i,j,l,x⟩ ⟨i',j',l',x'⟩ eq
   change i.val*(4*2048)+j.val*(2*2048)+l.val*(3*2048)+x.val=
      i'.val*(4*2048)+j'.val*(2*2048)+l'.val*(3*2048)+x'.val at eq
   simp only[<-mul_assoc,<-add_mul] at eq
   have A:=congrArg (fun b:ℕ=>b%2048) eq
   rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at A
   rw[A] at eq
   replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<2048 by decide) (Nat.add_right_cancel eq)
   have N:l.val=l'.val:=by
    have Q:l.val=0\/l.val=1:=by omega
    have E:l'.val=0\/l'.val=1:=by omega
    rcases Q with h|h<;>rcases E with O|O<;>omega
   have L:j.val=j'.val:=by omega
   have K:i.val=i'.val:=by omega
   rw[Fin.ext K,Fin.ext L,Fin.ext N,Fin.ext A]
  have D:=bound _ (FU u v w 10 1 1 2047 37 ((81919+3*S.U.natDegree)/37)
    (by decide) (by rw[f.len];decide) c (by omega) (by decide))
  omega
 left
 have D:=bound _ (f2D f B r I G (by omega) tail P g)
 omega
theorem jao (η:BF64 →+* F) (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Pb S M->m<=(M:ℤ))
 (rebWide:∀k:ℤ,(k=1024\/k=2048\/k=4096)\/k=4608∨k=2560->4*z+k<=y->
   (∀i,256*((Ny i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 Cases z y m d ∧ (y<=4*z+4095∨4*z+4097<=y∨18688<=y∨y<=9215∨2560<=d∨3*m+256<=y):=by
 have reb:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((Ny i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d:=fun k ok=>rebWide k (.inl ok)
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 have ld:(linear η Ih).natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
 have sp:=ueW η FY
 have hz:(linear η FY).coeff 0=0:=by
  by_contra ne
  obtain⟨j,hj⟩:=usv η FY 0 ne
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 have ap81:=idJ η f z y m d ze ye bound (fun k ok=>rebWide k (.inr (.inr ok)))
 refine ⟨?_,ap81⟩
 unfold Cases
 refine⟨?_,jap η f z y m d ze ye bound reb,⟨iHb η f z y m d ze ye bound reb,iqZ η f z y m d ze ye bound rebWide⟩,iqg η f z y m d ze ye bound reb,iAq η f z y m d ze ye bound reb,imc η f z y m ze ye bound,is2 η f z y m ze ye bound,by clear * - ap81;omega⟩
 by_cases yu:y<=7000
 ·left;assumption
 right
 by_cases yl:13568<=y
 ·left;assumption
 right
 have narrow (ht:Pb S ((20480+3*S.U.natDegree)/11)):11*m<=20480+3*y:=by
  have:=bound _ ht
  omega
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 ·left
  exact narrow (fO3 f hd le (cxK η) 1166 11 (by omega) (by decide) (by decide) (by omega) (by omega))
 obtain⟨s,pd⟩:=Nat.exists_eq_add_of_le lt.le
 by_cases ne:¬16∣s
 ·exact Or.inl (narrow (hDa f hd s pd (by omega) (by omega) ne (by omega)))
 by_cases eq:s=32
 ·subst s
  obtain⟨a,tail⟩:=btP f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
  ·refine Or.inr (Or.inl ⟨by omega,reb 4096 (Or.inr (Or.inr rfl)) (by omega) ?_⟩)
   intro i
   have hh:=bWB f sp hz (Or.inr rfl) (by decide) lo i
   omega
  exact .inl (narrow (lY6 f hd sp ld pd (by omega) tail hi))
 have cases:s=16\/s=48:=by omega
 by_cases HZ:40<=p.natDegree
 ·have hh:=bound _ (i4q f hd s pd cases (by omega))
  exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))))
 have t:=bound _ (i4p f hd s pd cases (by omega))
 have e:s=16:=by omega
 subst s
 by_cases high:37<=p.natDegree
 ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩)))))
 by_cases aot:p.natDegree<=33
 ·exact .inr (.inr (.inl ⟨by omega,by omega⟩))
 obtain⟨a,tail⟩:=btP f.en pd (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+12)
 ·have drop:1024<=d:=by
   refine reb 1024 (Or.inl rfl) (by omega) ?_
   intro i
   have hh:=bWB f sp hz (Or.inl rfl) (by decide) lo i
   omega
  right;right;right
  obtain small|EV:=le_or_gt p.natDegree 35
  ·exact .inl ⟨by omega,by omega,by omega,drop⟩
  exact .inr (.inl ⟨by omega,by omega,by omega,drop⟩)
 exact .inl (narrow (lY5 f hd sp ld pd (by omega) tail hi))
end ProximityPrize.SubmissionBinaryLower.DE.umB
