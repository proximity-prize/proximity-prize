import ProximityPrize.SubmissionBinaryLower.FlexFanBench68
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
lemma lOu{I:Type} [Fintype I]{D:I->I->ℝ}{p:I->ℕ}{r:I->ℝ}{A:ℝ}
 (g:∀i j,0<=D i j)(d:∀i,p i=0\/p i=1)(e:∀i,0<=r i)
 (k:∀i,p i=1->anL D r i<=A)(f:0<A)
 (a:∀η:ℝ,∀u:I->ℝ,0<=η^2*(5/6)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 ∑i,r i*p i<=5/6*A:=by
 let w:=fun i=>r i*p i
 have m (i:I):0<=w i:=mul_nonneg (e _) (by positivity)
 have n (i:I):w i<=r i:=by
  rcases d i with h|h<;>simp[w,h,e]
 have c:(∑i,w i*(∑j,D i j*w j))<=(∑i,w i)*A:=by
  rw[Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases d i with h|h
  ·simp[w,h]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
    (fun j _=>mul_le_mul_of_nonneg_left (n j) (g i j))).trans (k i h)) (m i)
 have l:(∑i,w i*p i)=∑i,w i:=by
  apply Finset.sum_congr rfl
  intro i _
  rcases d i with h|h<;>simp[w,h]
 have b:=a (-A) w
 rw[l] at b
 change∑i,w i<=_
 apply le_of_mul_le_mul_left _ f
 linarith only[b,c]
namespace aiO
variable {I:Type} [Fintype I]{g B:L[X][X]}{d e:ℕ}{P Q:I->L[X]}
 {a p k M:I->ℕ}{w V c:ℕ}
lemma lOw[Infinite L](v:aiO g B d e P Q a k M)(b:∀i,0< M i)
  (O:∀i,2*p i<=M i)(sh:aHz P Q p 5){K:ℕ}(kp:0<K)(bd:∀i,p i=1->a i<=K)(o:KO g d P Q p w)
  (N:∀i,k i=a i+V+c*p i)
  (q:0< V->B.map (evalRingHom 0)≠0/\aEi g B d e P Q a k)
  (η z:ℝ)(le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(5/6)+((c:ℝ)-6*η)*(5/6*((K:ℝ)+V/3))
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain⟨m,_⟩:=uqR L
 obtain⟨h,r⟩:=a89 m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have s:0< R:=by unfold R;positivity
 have A (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have u:kernel P Q M =
   fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j):=by
  ext i j;exact(v.depth m b i j).symm
 have H (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(aaY.aeH m).d (v.tag m b i) (h.points R s j):=by
  rw[v.exacts m b h s A i]
  change _=_ + ∑j,(v.tag m b i).depth (h.points R s j)
  ring
 have U:0<=(V:ℝ)/3:=by positivity
 obtain⟨l,ln,lv,lu,lc⟩:=(aaY.aeH m).bcC (F:=Fin e)
  (v.tag m b) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R s) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn U) H (v.bhI m b h r s A)
  (by
   intro T
   by_cases C:0< V
   ·exact v.bOi m b (q C).2 s A (q C).1
   have W:V=0:=Nat.eq_zero_of_not_pos C
   exact v.bcF m b h s A (by simpa [W] using T))
 have n:=ux5 o v.pq O sh (.inr (.inl rfl))
 norm_num at n
 have t:=n η
 have S (i:I):p i=0\/p i=1:=by
  rcases o with z|⟨_,_,_,z⟩
  ·exact .inl (z _)
  rw[z];split<;>simp
 have G:∑i,l i*(p i:ℝ)<=5/6*((K:ℝ)+(V:ℝ)/3):=by
  rw[u] at n
  exact lOu (D:=fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j))
    (fun _ _=>(aaY.aeH m).nn _ _) S ln (by
     intro i J
     exact(lv i).le.trans (add_le_add_left (by exact_mod_cast bd i J) _)) (by positivity) n
 rw[u] at t ⊢
 refine u1G (D:=fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>aaY.sym _ _) lv _ _ _ _ _ _ G ?_ le t
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[N]
  push_cast
  exact le_of_eq (by ring)
 ·have u:=(OT h r v.bd v.rn).2
  rw[Fintype.card_fin] at u ⊢
  linarith only[u]
end aiO
lemma lOv{I:Type} [Fintype I]{D:I->I->ℝ}{p:I->ℕ}{r:I->ℝ}{A:ℝ}
 (g:∀i j,0<=D i j)(d:∀i,p i=0\/p i=1)(e:∀i,0<=r i)
 (k:∀i,p i=1->anL D r i<=A)(f:0<A)
 (a:∀η:ℝ,∀u:I->ℝ,0<=η^2*(3/4)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 ∑i,r i*p i<=3/4*A:=by
 let w:=fun i=>r i*p i
 have m (i:I):0<=w i:=mul_nonneg (e _) (by positivity)
 have n (i:I):w i<=r i:=by
  rcases d i with h|h<;>simp[w,h,e]
 have c:(∑i,w i*(∑j,D i j*w j))<=(∑i,w i)*A:=by
  rw[Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases d i with h|h
  ·simp[w,h]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
    (fun j _=>mul_le_mul_of_nonneg_left (n j) (g i j))).trans (k i h)) (m i)
 have l:(∑i,w i*p i)=∑i,w i:=by
  apply Finset.sum_congr rfl
  intro i _
  rcases d i with h|h<;>simp[w,h]
 have b:=a (-A) w
 rw[l] at b
 change∑i,w i<=_
 apply le_of_mul_le_mul_left _ f
 linarith only[b,c]
namespace aiO
variable {I:Type} [Fintype I]{g B:L[X][X]}{d e:ℕ}{P Q:I->L[X]}
 {a p k M:I->ℕ}{w V c:ℕ}
lemma lOx[Infinite L](v:aiO g B d e P Q a k M)(b:∀i,0< M i)
  (O:∀i,2*p i<=M i)(sh:aHz P Q p 3){K:ℕ}(kp:0<K)(bd:∀i,p i=1->a i<=K)(o:KO g d P Q p w)
  (N:∀i,k i=a i+V+c*p i)
  (q:0< V->B.map (evalRingHom 0)≠0/\aEi g B d e P Q a k)
  (η z:ℝ)(le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(3/4)+((c:ℝ)-6*η)*(3/4*((K:ℝ)+V/3))
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain⟨m,_⟩:=uqR L
 obtain⟨h,r⟩:=a89 m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have s:0< R:=by unfold R;positivity
 have A (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have u:kernel P Q M =
   fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j):=by
  ext i j;exact(v.depth m b i j).symm
 have H (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(aaY.aeH m).d (v.tag m b i) (h.points R s j):=by
  rw[v.exacts m b h s A i]
  change _=_ + ∑j,(v.tag m b i).depth (h.points R s j)
  ring
 have U:0<=(V:ℝ)/3:=by positivity
 obtain⟨l,ln,lv,lu,lc⟩:=(aaY.aeH m).bcC (F:=Fin e)
  (v.tag m b) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R s) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn U) H (v.bhI m b h r s A)
  (by
   intro T
   by_cases C:0< V
   ·exact v.bOi m b (q C).2 s A (q C).1
   have W:V=0:=Nat.eq_zero_of_not_pos C
   exact v.bcF m b h s A (by simpa [W] using T))
 have n:=ux5 o v.pq O sh (.inr (.inr (.inl rfl)))
 norm_num at n
 have t:=n η
 have S (i:I):p i=0\/p i=1:=by
  rcases o with z|⟨_,_,_,z⟩
  ·exact .inl (z _)
  rw[z];split<;>simp
 have G:∑i,l i*(p i:ℝ)<=3/4*((K:ℝ)+(V:ℝ)/3):=by
  rw[u] at n
  exact lOv (D:=fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j))
    (fun _ _=>(aaY.aeH m).nn _ _) S ln (by
     intro i J
     exact(lv i).le.trans (add_le_add_left (by exact_mod_cast bd i J) _)) (by positivity) n
 rw[u] at t ⊢
 refine u1G (D:=fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>aaY.sym _ _) lv _ _ _ _ _ _ G ?_ le t
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[N]
  push_cast
  exact le_of_eq (by ring)
 ·have u:=(OT h r v.bd v.rn).2
  rw[Fintype.card_fin] at u ⊢
  linarith only[u]
lemma lOA[Infinite L](v:aiO g B d e P Q a k M)
  (n:∀i,2*p i<=M i)(sh:aHz P Q p 3)(bd:∀i,p i=1->a i<=2)(f:KO g d P Q p w)
  (m:∀i,k i=a i+V+c*p i)
  (b:0< V->B.map (evalRingHom 0)≠0/\aEi g B d e P Q a k)
  (η z:ℝ)(q:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(3/4)+((c:ℝ)-6*η)*(3/4*(2+V/3))
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I)(hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have t (i:I)(hi:¬r i):(a i:ℝ)+V/3=0:=by
  have l:=v.cap i
  rw[m,zero i hi] at l
  simp[show a i=0 by omega,show V=0 by omega]
 have x (i:I)(hi:¬r i):(p i:ℝ)=0:=by
  have l:=n i;rw[zero i hi] at l
  simp[show p i=0 by omega]
 have u (i:I)(hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have s (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j o=>by simp[kernel,zero j o])
 rw[trim r _ t,trim r _ x,trim r _ u]
 simp only[s]
 exact(v.restrict r).lOx (fun i=>i.property) (fun i=>n i) (sh.restrict r) (K:=2) (by decide) (fun i=>bd i) (f.restrict r)
  (fun i=>m i) (fun h=>⟨(b h).1,(b h).2.restrict r⟩) η z q
end aiO
namespace aCt
variable {I:Type}{h B:L[X][X]}{e:ℕ}{P Q:I->L[X]}{a p k M:I->ℕ}{w V c u:ℕ}
variable (r:aCt h B e P Q a p w V c u)
include r
lemma mKl[Fintype I] [Infinite L](cap:∀i,3*a i+V+c*p i<=M i)(m:∀i,2*p i<=M i)(sh:aHz P Q p 5)(bd:∀i,p i=1->a i<=4)(d:∀i,0<M i)
  (η z:ℝ)(k:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(5/6)+((c:ℝ)-6*η)*(5/6*(4+V/3))
  <= ((resultant h B 4 e).rootMultiplicity 0:ℝ)+4*u+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 have v:=r.inputs cap
 have g (hv:0< V):(C (X^u)*B).map (evalRingHom 0)≠0 /\
   aEi h (C (X^u)*B) 4 e P Q a (azl a p V c):=by
  obtain⟨eq,bn⟩:=r.extra hv
  refine⟨by simpa [eq] using bn,?_⟩
  intro i
  obtain⟨A,ad,dv,se,aJH⟩:=r.cTS i
  exact⟨A,ad,dv,se hv,fun l=>False.elim ((not_lt.mpr r.hdeg.ge) l),aJH⟩
 have b:=v.lOw d m sh (K:=4) (by decide) bd r.aln (c:=c) (V:=V) (fun i=>rfl) g η z k
 have f:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw[resultant_C_mul_right,<-pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw[f] at b
 push_cast at b
 exact b
end aCt
variable {I:Type}{h H B:L[X][X]}{e d:ℕ}{P Q:I->L[X]}
 {a p k M:I->ℕ}{w c u b g:ℕ}{z:ℝ}{x:L}
lemma lvR[Infinite L] [Fintype I] [Nonempty I](r:aCt h B e P Q a p 4 (2*g) 0 0)
 (bd:∀i,p i=1->a i<=4)(l:13<=e)(f:e<=15)(j:g<=1)(c:aHz P Q p 5):
 umF h B e P Q a p g<=(if e=13 then 9/2 else 5):=by
 have b (i:I):3*a i+2*g+0*p i<=ad6 a p g 1 i:=by unfold ad6 aoi;omega
 have d (i:I):2*p i<=ad6 a p g 1 i:=by unfold ad6 aoi;omega
 have v:=r.mKl b d c bd (by intro i;unfold ad6;omega)
   (ue3 e) (UT e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have k:=div_mul_cancel₀ (UT e) n
 unfold umF
 rcases show g=0\/g=1 by omega with rfl|rfl
 ·interval_cases e<;>norm_num[UT,ue3,uhc] at v ⊢<;>linarith only[v]
 rw[mul_add,show 6*(UT e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((2*1:ℕ):ℝ)/3))=4*UT e by
   rw[<-mul_assoc,mul_assoc 6,k];norm_num;ring] at v
 interval_cases e<;>norm_num[UT,ue3,uhc] at v ⊢<;>linarith only[v]
