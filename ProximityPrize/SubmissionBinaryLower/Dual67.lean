import ProximityPrize.SubmissionBinaryLower.AuxTransfer63
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial Ew Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] [Infinite L]
variable {I:Type}{P Q:I->L[X]}{p:I->ℕ}{x:L}{f h H:L[X][X]}
lemma fvk(c:¬Oi (f.comp (C (C x)+X)) 5):
 ∃T:L[X],T.eval 0=x/\¬X^5∣f.eval T:=by
 let B:=f.comp (C (C x)+X)
 have e:B≠0:=by
  intro h
  apply c
  change Oi B 5
  rw[h]
  intro i j _
  simp
 obtain⟨m,ord,strict⟩:=fup B e
 have b:m<5:=by
  by_contra! a
  exact c (djn B a ord)
 obtain⟨V,eq⟩:=upL B m ord
 have g:=uxE B V m ord strict eq
 obtain⟨u,hu⟩:=Infinite.exists_notMem_finset (residue V).roots.toFinset
 have k:(residue V).eval u≠0:=fun h=>hu (Multiset.mem_toFinset.mpr ((mem_roots g).mpr h))
 refine⟨C x+X*C u,by simp,?_⟩
 have d:(afW B).eval (C u)=f.eval (C x+X*C u):=by
  simp only[afW,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,B,eval_add]
 intro h
 rw[<-d,eq,eval_mul,eval_pow,eval_C] at h
 have v:X^(m+1)∣X^m*V.eval (C u):=(pow_dvd_pow _ b).trans h
 rw[pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),X_dvd_iff,
   coeff_zero_eq_eval_zero,ute,eval_C] at v
 exact k v
lemma hVb(d:f.natDegree<=5)(j:H.natDegree=4)
 (b:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
 (c:h=C (X^1)*H)
 (q:¬Oi (f.comp (C (C x)+X)) 5\/¬Oi (h.comp (C (C x)+X)) 5):
 KO f 5 P Q p 4\/KO H 4 P Q p 3:=by
 rcases q with q|q
 ·obtain⟨T,te,no⟩:=fvk q
  have k:f.eval T≠0:=by intro z;exact no (z ▸ dvd_zero _)
  have l:(f.eval T).rootMultiplicity 0<=4:=by
   by_contra! e
   apply no
   simpa using (le_rootMultiplicity_iff (a:=(0:L)) k).mp (show 5<=(f.eval T).rootMultiplicity 0 by omega)
  exact .inl (.inr ⟨T,by rwa [bro _ _ _ d],by rwa [bro _ _ _ d],fun i=>by rw[te,b]⟩)
 obtain⟨T,te,no⟩:=fvk q
 right
 apply a4T j b
 refine⟨T,te,?_⟩
 intro g
 apply no
 rw[c,eval_mul,eval_C,show (5:ℕ)=1+(3+1) by decide,pow_add]
 exact mul_dvd_mul dvd_rfl g
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
section
lemma lWZ{D:I->I->ℝ}{a p r t:I->ℝ}{V c η e d ρ W:ℝ}
 (g:∀i j,D i j=D j i)
 (q:∀i,anL D r i=a i)(s:∀i,anL D t i=1)
 (f:∑i,(3*a i+V+c*p i)*r i<=d)
 (m:∑i,(3*a i+W+c*p i)*t i<=e)
 (le:c<=6*η)
 (k:∀u:I->ℝ,0<=η^2*ρ+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 3*∑i,r i+W*∑i,t i+c*∑i,t i*p i<=e /\
 ∀z l:ℝ,6*z*∑i,a i+6*z*η*∑i,p i-d-3*z^2*∑i,∑j,D i j<=
  3*η^2*ρ+(6*η-c)*∑i,r i*p i-V*∑i,r i+
   6*l*((∑i,r i)-z*Fintype.card I+η*∑i,t i*p i)+3*l^2*∑i,t i:=by
 have b:(∑i,a i*t i)=∑i,r i:=by
  simp only[<-q,anL,Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
   _=anL D t j*r j:=by
    simp only[anL,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw[g i j];ring
   _=_:=by rw[s,one_mul]
 constructor
 ·apply le_trans _ m
  rw[<-b]
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by ring))
 intro z l
 let v:=fun i=>r i+l*t i
 have w (i:I):anL D v i=a i+l:=by
  calc
   _=anL D r i+l*anL D t i:=by
    simp only[anL,v,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
   _=_:=by rw[q,s,mul_one]
 have n:(∑i,v i*p i)=(∑i,r i*p i)+l*∑i,t i*p i:=by
  simp only[v,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
 have o:(∑i,(3*(a i+l)+c*p i)*v i) <=
   d+(6*l-V)*∑i,r i+3*l^2*∑i,t i+c*l*∑i,t i*p i:=by
  rw[show (6*l-V)*∑i,r i=(3*l-V)*∑i,r i+3*l*∑i,a i*t i by rw[b];ring]
  apply le_trans _ (add_le_add_left (add_le_add_left (add_le_add_left f _) _) _)
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by unfold v;ring))
 have h:=u1G v g w c _ _ η z ρ n.le o le k
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
 linarith only[h]
lemma meL{I:Type} [Fintype I]{D:I->I->ℝ}{p:I->ℕ}{r:I->ℝ}{A ρ:ℝ}
 (g:∀i j,0<=D i j)(d:∀i,p i=0\/p i=1)(e:∀i,0<=r i)
 (k:∀i,p i=1->anL D r i<=A)(f:0<A)
 (a:∀η:ℝ,∀u:I->ℝ,0<=η^2*(ρ)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 ∑i,r i*p i<=ρ*A:=by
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
def diY(p:I->ℕ)(ρ:ℝ)(a:I->I->ℝ):Prop:=
 ∀η:ℝ,∀u:I->ℝ,0<=η^2*ρ+2*η*(∑i,u i*p i)+∑i,u i*(∑j,a i j*u j)
namespace aiO
variable {g B:L[X][X]}{d e:ℕ}{P Q:I->L[X]}{a p k M:I->ℕ}{w V c:ℕ}
lemma ftQ[Infinite L](v:aiO g B d e P Q a k M)(b:∀i,0< M i)
  (A:KO g d P Q p w)
  (ks:∀i,k i=a i+V)
  {f:L[X][X]}{s n o:ℕ}(S:n=1\/n=3)(vb:o<=V)(fd:f.natDegree<=s)(fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(n*a i+o)∣form f s (P i) (Q i))
  (η ρ:ℝ)(le:0<=6*η)(C:diY p ρ (kernel P Q M)):
  ∃R T H U:ℝ,0<=R/\0<=T/\0<=H/\0<=U/\H<=R/\H<=w/\
   ((∃u:L[X][X],u.natDegree<=5/\(∀i,X^(a i)∣form u 5 (P i) (Q i))/\KO u 5 P Q p 2)->H<=2) /\
   U<=T/\U<=ρ /\
   n*R+o*T<=s /\
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j<=
     3*η^2*ρ+6*η*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain⟨m,_⟩:=uqR L
 obtain⟨h,r⟩:=a89 m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have E:0< R:=by unfold R;positivity
 have J (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have K:kernel P Q M=
   fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j):=by
  ext i j;exact(v.depth m b i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(aaY.aeH m).d (v.tag m b i) (h.points R E j):=v.exacts m b h E J i
 obtain⟨F⟩:=b05 m (show f≠0 by intro z;apply fp;rw[z,Polynomial.map_zero]) fd
 have bf:(aaY.aeH m).bBx (v.tag m b) (fun i=>(n:ℝ)*a i+o) (F.points R E):=by
  intro u
  refine⟨F.points R E,?_,le_rfl⟩
  rw[<-F.ceL fd fp]
  intro i _
  have cap:(n:ℝ)*a i+o<=(M i:ℝ):=by
   have:=v.cap i
   rw[ks] at this
   exact_mod_cast (by rcases S with rfl|rfl<;>omega:n*a i+o<=M i)
  apply F.lower (v.tag m b i) (a0H (v.qn i)) _ E cap (cap.trans (J i))
  have O:=bzW m (pay i)
  rw[aGb] at O
  push_cast at O
  exact O
 obtain⟨l,ln,lv,lu,lc⟩:=(aaY.aeH m).bcC (F:=Fin e)
  (v.tag m b) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R E) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.bhI m b h r E J) (v.bcF m b h E J)
 obtain⟨t,tn,tv,tu,tc⟩:=(aaY.aeH m).edv (v.tag m b) bf
 have pu (i:I):(p i:ℝ)<=1:=by
  rcases A with q|⟨T,_,_,q⟩
  ·simp[q]
  rw[q];split<;>norm_num
 have bd (s:I->ℝ)(sn:∀i,0<=s i):∑i,s i*p i<=∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i<=(w:ℝ):=by
  simpa using A.upper v m b h E (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have pp (i:I):p i=0\/p i=1:=by
  rcases A with u|⟨_,_,_,u⟩
  ·exact .inl (u _)
  rw[u];split<;>simp
 unfold diY at C
 rw[K] at C ⊢
 have th:∑i,t i*p i<=ρ:=by
  rw[<-mul_one ρ]
  exact meL (D:=fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j))
    (fun _ _=>(aaY.aeH m).nn _ _) pp tn (fun i _=>(tv i).le) one_pos C
 let W:ℝ:=if n=1 then 3 else 1
 have G:(∑i,(3*(a i:ℝ)+(V:ℝ)+0*p i)*l i)<=((resultant g B d e).rootMultiplicity 0:ℝ):=by
  apply le_trans _ (lc.trans _)
  ·apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have K:=(OT h r v.bd v.rn).2
  rw[Fintype.card_fin] at K ⊢
  linarith only[K]
 have N:(∑i,(3*(a i:ℝ)+W*o+0*p i)*t i)<=W*s:=by
  rw[Fintype.card_fin] at tc
  have q:=mul_le_mul_of_nonneg_left tc (by unfold W;split<;>norm_num:0<=W)
  rw[Finset.mul_sum] at q
  apply le_trans _ q
  apply Finset.sum_le_sum
  intro i _
  rcases S with rfl|rfl<;>norm_num[W]<;>exact le_of_eq (by ring)
 have a0:=lWZ (D:=fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=V) (c:=0)
  (fun _ _=>aaY.sym _ _) lv tv G N le (C η)
 refine⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,
  Finset.sum_nonneg (fun i _=>ln i),Finset.sum_nonneg (fun i _=>tn i),
  Finset.sum_nonneg (fun i _=>mul_nonneg (ln i) (by positivity)),
  Finset.sum_nonneg (fun i _=>mul_nonneg (tn i) (by positivity)),
  bd l ln,lh,?_,bd t tn,th,?_,?_⟩
 ·rintro⟨u,ud,up,trial2⟩
  have uc (i:I):a i<=M i:=by have:=v.cap i;omega
  simpa using v.ei4 m b E J ud up trial2 uc ln lv
 ·have vv:=a0.1
  rcases S with rfl|rfl<;>norm_num[W] at vv ⊢<;>linarith only[vv]
 simpa only[sub_zero] using a0.2
lemma l1C[Infinite L](v:aiO g B d e P Q a k M)(n:∀i,0< M i)
  (h:KO g d P Q p w)
  (r:∀i,k i=a i+V)
  {f:L[X][X]}{s b c:ℕ}(u:b=1\/b=3)(x:c<=V)(o:f.natDegree<=s)(q:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(b*a i+c)∣form f s (P i) (Q i))
  (η ρ:ℝ)(t:0<=6*η)(m:diY p ρ (kernel P Q M)):
  ∃R T H U:ℝ,0<=R/\0<=T/\0<=H/\0<=U/\H<=R/\H<=w/\U<=T/\U<=ρ /\
   b*R+c*T<=s /\
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j<=
     3*η^2*ρ+6*η*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain⟨R,T,H,U,rn,tn,hn,un,hr,hw,_,ut,uo,vb',OZ⟩:=
  v.ftQ n h r u x o q pay η ρ t m
 exact⟨R,T,H,U,rn,tn,hn,un,hr,hw,ut,uo,vb',OZ⟩
