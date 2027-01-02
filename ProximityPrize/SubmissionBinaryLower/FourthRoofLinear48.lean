import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO
namespace uez
variable (v:p.NO)
section
def gap(z y:K):=HE.x q z+HE.x q y
def mix(z y:K):=j.A*(gap (q:=q) z y)^2*v.V^4+
 f.H*p.g*v.t^2*v.V^2*p.r z^2*p.r y^2
lemma bUt(a:q=1\/q=2){y z:K}(b:y≠z):gap (q:=q) y z≠0:=by
 intro e
 have t:=congrArg (fun p:K[X]=>p^2) e
 unfold gap at t
 change (HE.x q y+HE.x q z)^2=0^2 at t
 rw[add_pow_char _ _ 2,zero_pow (by decide:2≠0)] at t
 apply(uoh a b).ne_zero
 rw[sub_eq_add_neg,CharTwo.neg_eq]
 exact t
lemma dSZ(z y:K):(gap (q:=q) z y).natDegree=0:=
 Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by simp[HE.x]))
lemma gal(g:q=1\/q=2){z y:K}(o:z≠y)
  {d m:ℕ}(a:(p.r z).natDegree=d)(b:(p.r y).natDegree=d)
  (l:(j.Pz z).natDegree<=m)(r:(j.Pz y).natDegree<=m):
  (mix v z y).natDegree<=4*d+4*v.t.natDegree+m:=by
 have f:gap (q:=q) z y^2*mix v z y=
   p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y:=by
  have e:=v.Bk z y
  rw[add_assoc] at e
  have u:=(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
  rw[<-u]
  unfold mix HE.Iu.NO.u gap
  ring
 by_cases n:mix v z y=0
 ·rw[n,natDegree_zero];omega
 apply(natDegree_le_of_dvd (dvd_mul_left _ (gap (q:=q) z y^2)) (mul_ne_zero
  (pow_ne_zero 2 (bUt g o)) n)).trans
 rw[f]
 have c (w k:K)(s:(p.r w).natDegree=d)(h:(j.Pz k).natDegree<=m):
   (p.r w^4*v.t^4*j.Pz k).natDegree<=4*d+4*v.t.natDegree+m:=
  natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (by simp[s,natDegree_pow])) h)
 exact(natDegree_add_le _ _).trans (max_le (c y z b l) (c z y a r))
lemma cancel(z y w:K):
  mix v z y*p.r w^2+mix v z w*p.r y^2=j.A*v.V^4*gap (q:=q) y w^2*p.r z^2:=by
 have a:gap (q:=q) z y*p.r w+gap (q:=q) z w*p.r y=gap (q:=q) y w*p.r z:=by
  unfold gap HE.Iu.r
  linear_combination (HE.x q z*p.r₀+HE.x q y*HE.x q w*p.r₁)*
   CharTwo.two_eq_zero (R:=K[X])
 have e:=congrArg (fun q:K[X]=>q^2) a
 change (_+_)^2=(_*_)^2 at e
 rw[add_pow_char _ _ 2] at e
 unfold mix
 linear_combination j.A*v.V^4*e+
  f.H*p.g*v.t^2*v.V^2*p.r z^2*p.r y^2*p.r w^2*CharTwo.two_eq_zero (R:=K[X])
end
section
lemma triple(B:q=1\/q=2){z y x:K}
  (D:p.Tt z)(yn:p.Tt y)
  (zy:z≠y)(zx:z≠x)(J:y≠x){d m:ℕ}
  (a:(p.r z).natDegree=d)(b:(p.r y).natDegree=d)(c:(p.r x).natDegree=d)
  (l:(j.Pz z).natDegree<=m)(r:(j.Pz y).natDegree<=m)(s:(j.Pz x).natDegree<=m)
  (C:v.V≠0):
  j.A.natDegree+4*v.V.natDegree<=4*d+4*v.t.natDegree+m /\
  f.H.natDegree+p.g.natDegree+2*v.V.natDegree<=2*v.t.natDegree+m:=by
 have E:=gal v B zy a b l r
 have F:=gal v B zx a c l s
 have w:=pow_ne_zero 4 C
 have G:=mul_ne_zero j.an w
 have R:=(natDegree_add_le _ _).trans (max_le_max
  (natDegree_mul_le.trans (Nat.add_le_add E (le_refl (p.r x^2).natDegree)))
  (natDegree_mul_le.trans (Nat.add_le_add F (le_refl (p.r y^2).natDegree))))
 rw[cancel,natDegree_mul (mul_ne_zero G (pow_ne_zero 2 (bUt B J))) (pow_ne_zero 2 D.rn),
  natDegree_mul G (pow_ne_zero 2 (bUt B J)),natDegree_mul j.an w] at R
 simp only[natDegree_pow,dSZ,a,b,c] at R
 have o:j.A.natDegree+4*v.V.natDegree<=4*d+4*v.t.natDegree+m:=by omega
 have n:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
  (p:=j.A) (q:=gap (q:=q) z y^2)) (le_refl (v.V^4).natDegree))
 have L:=(natDegree_sub_le _ _).trans (max_le_max E n)
 unfold mix at L
 rw[add_sub_cancel_left] at L
 have e:=mul_ne_zero f.hn p.gn
 have h:=mul_ne_zero e (pow_ne_zero 2 v.tn)
 have k:=mul_ne_zero h (pow_ne_zero 2 C)
 have u:=mul_ne_zero k (pow_ne_zero 2 D.rn)
 rw[natDegree_mul u (pow_ne_zero 2 yn.rn),natDegree_mul k (pow_ne_zero 2 D.rn),
  natDegree_mul h (pow_ne_zero 2 C),natDegree_mul e (pow_ne_zero 2 v.tn),
  natDegree_mul f.hn p.gn] at L
 simp only[natDegree_pow,dSZ,a,b] at L
 exact⟨o,by omega⟩
def SK(v:p.NO)(z:K):=v.V.natDegree-((p.r z).natDegree+v.t.natDegree+wY)
def safe(v:p.NO)(g:Model u₀ u₁ q)(z:K):Prop:=
 (f.a z).natDegree+4*SK v z<=g.WF-5242874 /\
 (f.H*f.b z).natDegree+2*SK v z<=g.WF-5242874+2*wY
end
section
lemma iHW(l:Pin f w g P Az)(G:q=1\/q=2)(u:p.dxv){z y x:K}
  (B:z∈u.U)(yn:y∈u.U)(C:x∈u.U)
  (zy:z≠y)(zx:z≠x)(N:y≠x)
  (L:(j.h z).natDegree<=(j.h y).natDegree)
  (J:(j.h z).natDegree<=(j.h x).natDegree):safe v g z:=by
 let k:=g.WF-5242874
 let m:=k+4*wY-(j.h z).natDegree
 have n (w:K)(h:w∈u.U):(f.a w).natDegree<=k /\
   (f.H*f.b w).natDegree<=k+2*wY/\(f.c w).natDegree<=k+4*wY:=by
  have mem:=(u.good w h).mem
  have d:=afM (l.d w mem).D
  rw[<-l.a,<-l.b,<-l.c,cost,(l.d w mem).weight] at d
  have c:g.WF+1-5*wY=k:=by
   change g.WF.succ-(5242874:ℕ).succ=g.WF-5242874
   exact Nat.succ_sub_succ _ _
  rwa [c] at d
 have o (w:K)(h:w∈u.U)(hh:(j.h z).natDegree<=(j.h w).natDegree):(j.Pz w).natDegree<=m:=by
  have t:=(n w h).2.2
  have mem:=(u.good w h).mem
  by_cases zero:j.Pz w=0
  ·simp[zero]
  rw[show f.c w=j.h w*j.Pz w from j.ec w mem,natDegree_mul (j.hn w mem) zero] at t
  unfold m
  omega
 have a:=n z B
 unfold safe
 by_cases e:SK v z=0
 ·rw[e];exact⟨by simpa [k] using a.1,by simpa [k] using a.2.1⟩
 have M:v.V≠0:=by intro t;simp[SK,t] at e
 have s:=u.good z B
 obtain⟨E,F⟩:=triple v G s (u.good y yn) zy zx N rfl (u.abl y yn z B)
  (u.abl x C z B) (o z B le_rfl) (o y yn L) (o x C J) M
 have h:=j.hn _ s.mem
 have O:(f.a z).natDegree=(j.h z).natDegree+j.A.natDegree:=by rw[j.ea _ s.mem,natDegree_mul h j.an]
 have Q:(f.H*f.b z).natDegree=f.H.natDegree+((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree):=by
  rw[p.br _ s.mem,natDegree_mul f.hn
   (mul_ne_zero (mul_ne_zero h p.gn) (pow_ne_zero _ s.rn)),
   natDegree_mul (mul_ne_zero h p.gn) (pow_ne_zero _ s.rn),
   natDegree_mul h p.gn,natDegree_pow]
 unfold m at E F
 unfold k at E F a
 unfold SK at e ⊢
 omega
lemma Ov(a:Pin f w g P Az)(b:q=1\/q=2)(u:p.dxv):
  ∃U⊆u.U,u.U.card<=U.card+2/\∀z∈U,safe v g z:=by
 let L:=u.U.filter (fun z=>¬safe v g z)
 have k:L.card<=2:=by
  by_contra! h
  obtain⟨z,hz,m⟩:=Finset.exists_min_image L (fun x=>(j.h x).natDegree)
   (Finset.card_pos.mp (by omega))
  have l:=Finset.card_erase_add_one hz
  obtain⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<(L.erase z).card)
  have r:=Finset.card_erase_add_one hy
  obtain⟨x,hx⟩:=Finset.card_pos.mp (by omega:0<((L.erase z).erase y).card)
  obtain⟨yx,hx⟩:=Finset.mem_erase.mp hx
  obtain⟨zx,cx⟩:=Finset.mem_erase.mp hx
  obtain⟨zy,cy⟩:=Finset.mem_erase.mp hy
  obtain⟨cz,n⟩:=Finset.mem_filter.mp hz
  exact n (iHW v a b u cz (Finset.mem_filter.mp cy).1 (Finset.mem_filter.mp cx).1
   zy.symm zx.symm yx.symm (m y cy) (m x cx))
 refine⟨u.U.filter (safe v g),Finset.filter_subset _ _,?_,fun _ h=>(Finset.mem_filter.mp h).2⟩
 have:=Finset.card_filter_add_card_filter_not (s:=u.U) (safe v g)
 unfold L at k
 omega
end
end uez
end HE.Iu.NO
namespace unc
lemma swap(L:Finset K)(l:L.Nonempty)(M:ℕ)
  (f:K->K->Prop) [∀z y,Decidable (f z y)]
  (v:∀y∈L,∃V⊆L,L.card<=V.card+M/\∀z∈V,f z y):
  ∃z∈L,∃V⊆L,L.card<=V.card+M/\∀y∈V,f z y:=by
 let c:=fun z=>(L.filter (fun y=>f z y)).card
 let d:=fun y=>(L.filter (fun z=>f z y)).card
 have j:(∑z∈L,c z)=∑y∈L,d y:=by
  unfold c d
  simp only[Finset.card_eq_sum_ones,Finset.sum_filter]
  rw[Finset.sum_comm]
 obtain⟨z,hz,b⟩:=Finset.exists_max_image L c l
 have e:L.card*L.card<=L.card*(c z+M):=by
  calc
   _= ∑ _y∈L,L.card:=by simp
   _ <= ∑ y∈L,(d y+M):=Finset.sum_le_sum fun y m=>by
    obtain⟨V,sub,sz,t⟩:=v y m
    exact sz.trans (Nat.add_le_add_right
     (Finset.card_le_card (fun x g=>Finset.mem_filter.mpr ⟨sub g,t _ g⟩:V⊆_)) _)
   _= ∑ a∈L,(c a+M):=by rw[Finset.sum_add_distrib,Finset.sum_add_distrib,j]
   _ <= ∑ _a∈L,(c z+M):=Finset.sum_le_sum fun a k=>Nat.add_le_add_right (b _ k) _
   _=_:=by simp
 exact⟨z,hz,L.filter (fun y=>f z y),Finset.filter_subset _ _,
  Nat.le_of_mul_le_mul_left e (Finset.card_pos.mpr l),fun _ h=>(Finset.mem_filter.mp h).2⟩
def graph(w:f.abH)(z:K):=f.a z*(w.P z)^4+f.H*f.b z*(w.P z)^2+f.c z
lemma deg(w:f.abH)(y:K)(a:y∈S):(graph w y).natDegree<=4576899:=by
 apply(natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ((f.cd y a).trans (by decide))
 ·apply natDegree_mul_le.trans
  have:=f.ad y a
  rw[natDegree_pow]
  have:=w.pd y a
  omega
 ·apply natDegree_mul_le.trans
  have:=(natDegree_mul_le (p:=f.H) (q:=f.b y)).trans (Nat.add_le_add f.hu (f.bd y a))
  rw[natDegree_pow]
  have:=w.pd y a
  omega
end unc
namespace HE.Iu.NO
variable (v:p.NO)
open unc
structure aly {v:p.NO}{w:f.abH}(u:v.Equiv w)(g:Model u₀ u₁ q)(B:K->K[X]):Prop where
 rn:IsCoprime (p.r u.z) jF
 rt:IsCoprime (p.r u.z) v.t
 ra:IsCoprime (p.r u.z) j.A
 safe:uez.safe v g u.z
 cover: ∃U⊆u.V,u.V.card<=U.card+55000000 /\
  ∀y∈U,IsCoprime (p.r u.z) (p.xh y*graph w y*B y)/\uez.safe v g y
lemma lpz(w:f.abH)(s:f.axo)(O:q=1\/q=2)(u:p.dxv)
  (R:Pin f w g P Az)(pa:TD.ueG S 84 f.a)(B:K->K[X])(ok:∀y:K,p.Tt y->B y≠0/\(B y).natDegree<=40000000):
  ∃e:v.Equiv w,aly e g B:=by
 have sz:=u.size
 have wa:=u.Di
 obtain⟨x,hx⟩:=Finset.card_pos.mp (by omega:0< u.U.card)
 have nx:p.xh x≠0:=mul_ne_zero (j.hn x (u.good x hx).mem) (u.good x hx).rn
 obtain⟨F₀,fsub,fsz,Ov⟩:=uez.Ov v R O u
 obtain⟨W,subF,szW,XA⟩:=p.clean O F₀ _ nx
 have o:=subF.trans fsub
 have:=p.xhd (u.good x hx)
 have nn:jF≠0:=by
  intro e
  simpa [e] using UZ
 obtain⟨L,sl,szl,cl⟩:=p.clean O W _ (mul_ne_zero nn (mul_ne_zero v.tn j.an))
 have td:=v.td s (u.good x hx)
 have ad:=j.ad
 rw[natDegree_mul nn (mul_ne_zero v.tn j.an),natDegree_mul v.tn j.an,UZ] at szl
 have lu:L⊆u.U:=sl.trans o
 have lo (y:K)(m:y∈L):
   ∃W⊆L,L.card<=W.card+(337391+4576899+40000000)/\∀z∈W,IsCoprime (p.r z) (p.xh y*graph w y*B y):=by
  have N:=u.good y (lu m)
  have i:p.xh y≠0:=mul_ne_zero (j.hn y N.mem) N.rn
  have fn:graph w y≠0:=w.fn y N.mem
  obtain⟨bn,bd⟩:=ok y N
  obtain⟨V,st,k,l⟩:=p.clean O L _ (mul_ne_zero (mul_ne_zero i fn) bn)
  rw[natDegree_mul (mul_ne_zero i fn) bn,natDegree_mul i fn] at k
  have:=p.xhd N
  have:=unc.deg w y N.mem
  exact⟨V,st,by omega,l⟩
 obtain⟨z,hzL,V,sv,szv,gv⟩:=unc.swap L (Finset.card_pos.mp (by omega)) (337391+4576899+40000000)
  (fun z y=>IsCoprime (p.r z) (p.xh y*graph w y*B y)) lo
 have J:=sl hzL
 have A:=o J
 have G:=u.good z A
 have Q:=p.iBc z x (u.flat z A x hx) (XA z J)
 obtain⟨F,fd,fe⟩:=pa (f.a z).natDegree
 have n:(f.a z).coeff (f.a z).natDegree≠0:=leadingCoeff_ne_zero.mpr (f.an z G.mem)
 have fn:F≠0:=by
  intro e
  exact n ((fe z G.mem).trans (by rw[e,eval_zero]))
 have fc:F.roots.toFinset.card<=84:=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans fd)
 let D:=u.U \ F.roots.toFinset
 have M(x:K)(hx:x∈D):(j.h z).natDegree<=(j.h x).natDegree:=by
  obtain⟨hv,hn⟩:=Finset.mem_sdiff.mp hx
  have mem:=(u.good x hv).mem
  have d:(f.a z).natDegree<=(f.a x).natDegree:=by
   by_contra! h
   apply hn
   rw[Multiset.mem_toFinset,mem_roots fn]
   exact(fe x mem).symm.trans (coeff_eq_zero_of_natDegree_lt h)
  rw[j.ea _ G.mem,j.ea _ mem,natDegree_mul (j.hn z G.mem) j.an,natDegree_mul (j.hn x mem) j.an] at d
  lia
 have l:u.U.card<=D.card+84:=by
  have e:=Finset.card_sdiff_add_card_inter u.U F.roots.toFinset
  have c:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=u.U) (s₂:=F.roots.toFinset))).trans fc
  unfold D
  omega
 have E:D⊆u.U:=Finset.sdiff_subset
 let strip (y:K)(m:y∈D):p.aG6 z y:=Classical.choice (u.strip z A y (E m))
 have C (T:Finset K)(ss:T⊆D)(sz:48000000<=T.card)(Di:S.card<=T.card+510000000)
   (ce:∀y∈T,v.cE w z y=0): ∃e:v.Equiv w,aly e g B:=
  have o:T⊆u.U:=ss.trans E
  ⟨⟨z,T,sz,Di,G,Q,fun y m=>u.good y (o m),fun y m=>u.abl z A y (o m),
   fun y m=>u.flat z A y (o m),fun y m=>u.strip z A y (o m),ce,fun y m=>v.jjw w s G
    (u.good y (o m)) (u.abl z A y (o m)) (u.flat z A y (o m)) (M y (ss m)) (strip y (ss m)) (ce y m)⟩,
    (cl z hzL).of_mul_right_left,(cl z hzL).of_mul_right_right.of_mul_right_left,
    (cl z hzL).of_mul_right_right.of_mul_right_right,Ov _ (subF J),T∩V,Finset.inter_subset_left,by
     have le:=Finset.card_le_card (Finset.union_subset o (sv.trans lu))
     have eq:=Finset.card_union_add_card_inter T V
     change T.card<=(T∩V).card+55000000
     omega,fun y m=>⟨gv y (Finset.mem_inter.mp m).2,Ov y (subF (sl (sv (Finset.mem_inter.mp m).2)))⟩⟩
 by_cases H: ∀y∈D,v.cE w z y=0
 ·exact C D Finset.Subset.rfl (by omega) (by omega) H
 push Not at H
 obtain⟨t,ht,et⟩:=H
 obtain⟨a⟩:=v.ratio w G (u.good t (E ht)) (u.abl z A t (E ht)) (u.flat z A t (E ht)) (M t ht) (strip t ht)
 obtain⟨T,st,szT,ct⟩:=p.clean O D _ (a.dn et)
 have:=a.f9f s
 apply C T st (by omega) (by omega)
 intro y m
 obtain⟨b⟩:=v.ratio w G (u.good y (E (st m))) (u.abl z A y (E (st m))) (u.flat z A y (E (st m))) (M y (st m)) (strip y (st m))
 by_contra n
 exact b.iXl a s Q (ct y m) n
end HE.Iu.NO
namespace unc
lemma bzp(R H:K[X])(n:H≠0)(k:ℕ)(d:H.natDegree<=k):
  ∃U V:K[X],H=U*V/\U∣R^k/\IsCoprime R V:=by
 induction k generalizing H with
 | zero=>
  have u:IsUnit H:=(bAR n).mpr (by omega)
  obtain⟨b,hb⟩:=isUnit_iff_exists_inv.mp u
  exact⟨1,H,by simp,one_dvd _,0,b,by rw[zero_mul,zero_add,mul_comm,hb]⟩
 | succ k ih=>
  obtain⟨g,r,t,gn,c,er,et⟩:=TD.bcR (A:=R) (B:=H) (Or.inr n)
  by_cases h:g.natDegree=0
  ·obtain⟨b,hb⟩:=isUnit_iff_exists_inv.mp ((bAR gn).mpr h)
   have j:IsCoprime g t:=⟨b,0,by rw[zero_mul,add_zero,mul_comm,hb]⟩
   refine⟨g,t,et,(show g∣R from ⟨r,er⟩).trans (dvd_pow_self _ (by omega)),?_⟩
   rw[er]
   exact j.mul_left c
  ·have f:=right_ne_zero_of_mul (et ▸ n:g*t≠0)
   rw[et,natDegree_mul gn f] at d
   obtain⟨U,V,e,a,b⟩:=ih t f (by omega)
   exact⟨g*U,V,by rw[et,e,mul_assoc],by rw[pow_succ'];exact mul_dvd_mul ⟨r,er⟩ a,b⟩
end unc
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open unc
lemma iGO(x:Pin f w g P Az){y:K}(e:y∈u.V)
  (a:IsCoprime (p.r u.z) (p.xh y)){U:K[X]}(c:U∣j.h u.z)(k:U∣p.r u.z^98000):
  p.r u.z^20*U^9∣(x.d u.z u.hz.mem).D.ResY:=by
 have d:IsCoprime U (p.xh y):=(show IsCoprime (p.r u.z^98000) (p.xh y) from a.pow_left).of_isCoprime_of_dvd_left k
 have b:IsCoprime (p.r u.z^20*U^9) ((j.h y)^9*(p.r y)^20):=
  ((a.of_mul_right_left.pow).mul_right a.of_mul_right_right.pow).mul_left
  ((d.of_mul_right_left.pow).mul_right d.of_mul_right_right.pow)
 apply b.dvd_of_dvd_mul_left
 rw[<-u.iYr x e,mul_comm (j.h u.z^9)]
 exact dvd_mul_of_dvd_left (mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd c _)) _
lemma formGraph(p:j.Iu)(w:f.abH){y:K}(a:y∈S):
  graph w y=j.h y*p.form y (w.P y) 1:=by
 rw[graph,j.ea _ a,p.br _ a,show f.c y=j.h y*j.Pz y from j.ec y a,
  HE.Iu.form]
 ring
lemma eyq(x:Pin f w g P Az){y:K}(a:y∈u.V):
  acq (x.d u.z u.hz.mem).D (u.ac3 y) (u.denom y)=
   j.h u.z*((p.r u.z)^4*v.t^4*p.form y (w.P y) 1):=by
 rw[<-x.aXr p,<-v.cQG y u.z,mul_one,mul_one]
 have e:v.u y u.z=v.u u.z y:=by unfold HE.Iu.NO.u;rw[add_comm]
 rw[e]
 rfl
lemma iNa(x:Pin f w g P Az){B:K->K[X]}(e:aly u g B){y:K}(c:y∈u.V)
  (a:IsCoprime (p.r u.z) (graph w y)){U l:K[X]}(m:j.h u.z=U*l)(k:IsCoprime (p.r u.z) l):
  let b:=acq (x.d u.z u.hz.mem).D (u.ac3 y) (u.denom y)
  b≠0/\∃M:K[X],b=p.r u.z^4*U*M/\IsCoprime M (p.r u.z):=by
 have n:=w.fn y (u.good y c).mem
 change graph w y≠0 at n
 rw[formGraph p w (u.good y c).mem] at n a
 dsimp only
 rw[u.eyq x c]
 refine⟨mul_ne_zero (j.hn u.z u.hz.mem) (mul_ne_zero
  (mul_ne_zero (pow_ne_zero 4 u.hz.rn) (pow_ne_zero 4 v.tn)) (right_ne_zero_of_mul n)),
  l*v.t^4*p.form y (w.P y) 1,by rw[m];ring,?_⟩
 exact((k.mul_right e.rt.pow_right).mul_right a.of_mul_right_right).symm
end HE.Iu.NO.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO
namespace uez
section
lemma lrL{c f g A B C b a:K[X]}{W d ix w:ℕ}
  (l:b≠0)(m:a≠0)(E:b.natDegree=d+w+ix)(H:a.natDegree=d)
  (D:c.natDegree<=W)
  (s:A.natDegree+4*(w+ix)+w<=W+1)
  (bd:B.natDegree+2*(w+ix)+w<=W+1)
  (u:C.natDegree+w<=W+1)
  (e:(a^6*c+a^4*f*b^2+a^2*g*b^4+
   (a*b*(A*b^4+B*b^2*a^2+C*a^4)).derivative).natDegree<=6*d+W):
  (a^2*f+b^2*g).natDegree+2*w+ix<=W+2*d:=by
 let L:=a^2*f+b^2*g
 let G:=A*b^4+B*b^2*a^2+C*a^4
 have v:(A*b^4).natDegree+w<=W+1+4*d:=by
  have:=natDegree_mul_le (p:=A) (q:=b^4)
  rw[natDegree_pow] at this
  lia
 have x:(B*b^2*a^2).natDegree+w<=W+1+4*d:=by
  have k:=natDegree_mul_le (p:=B*b^2) (q:=a^2)
  have h:=natDegree_mul_le (p:=B) (q:=b^2)
  rw[natDegree_pow] at k h
  lia
 have y:(C*a^4).natDegree+w<=W+1+4*d:=by
  have:=natDegree_mul_le (p:=C) (q:=a^4)
  rw[natDegree_pow] at this
  lia
 have z:G.natDegree+w<=W+1+4*d:=by
  have h:=(natDegree_add_le (A*b^4+B*b^2*a^2) (C*a^4)).trans (max_le_max (natDegree_add_le _ _) (le_refl _))
  dsimp[G]
  lia
 have r:(a*b*G).derivative.natDegree<=W+6*d+ix:=by
  by_cases h:(a*b*G).natDegree=0
  ·simp[derivative_of_natDegree_zero h]
  have:=natDegree_derivative_lt h
  have:=natDegree_mul_le (p:=a*b) (q:=G)
  have:=natDegree_mul_le (p:=a) (q:=b)
  lia
 have t:(a^6*c).natDegree<=W+6*d:=by
  have:=natDegree_mul_le (p:=a^6) (q:=c)
  rw[natDegree_pow] at this
  lia
 have o:(a^2*b^2*L).natDegree<=6*d+W+ix:=by
  have n:a^2*b^2*L=a^6*c+a^4*f*b^2+a^2*g*b^4+
    (a*b*G).derivative-(a^6*c+(a*b*G).derivative):=by
   unfold L
   ring
  rw[n]
  exact(natDegree_sub_le _ _).trans (max_le (e.trans (by lia))
   ((natDegree_add_le _ _).trans (max_le (by lia) (by lia))))
 by_cases j:L=0
 ·change L.natDegree+_+_<=_
  rw[j,natDegree_zero]
  lia
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero 2 m) (pow_ne_zero 2 l)) j,
  natDegree_mul (pow_ne_zero 2 m) (pow_ne_zero 2 l),natDegree_pow,natDegree_pow] at o
 change L.natDegree+_+_<=_
 lia
end
section
lemma mGg{j l a f c g:K[X]}{W d ix w:ℕ}
  (b:4*(w+ix)<=W)(p:a.natDegree=d+w+ix)(r:f.natDegree=d)
  (q:c.natDegree=d+w+ix)(s:g.natDegree=d)
  (y:a*g+c*f≠0)(x:(a*g+c*f).natDegree=2*d+w+ix)
  (s₁:(f^2*j+a^2*l).natDegree+2*w+ix<=W+2*d)
  (s₂:(g^2*j+c^2*l).natDegree+2*w+ix<=W+2*d):
  j.natDegree+2*w+ix<=W/\l.natDegree+4*w+3*ix<=W:=by
 let m:=f^2*j+a^2*l
 let o:=g^2*j+c^2*l
 let D:=a*g+c*f
 have t (u v:K[X])(k:ℕ)(u0:u.natDegree=k)(v0:v.natDegree=k):
   (u^2*o+v^2*m).natDegree+2*w+ix<=W+2*d+2*k:=by
  have:=(natDegree_add_le (u^2*o) (v^2*m)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  rw[natDegree_pow,natDegree_pow] at this
  change m.natDegree+2*w+ix<=W+2*d at s₁
  change o.natDegree+2*w+ix<=W+2*d at s₂
  lia
 constructor
 ·by_cases n:j=0
  ·rw[n,natDegree_zero];lia
  have h:=(t a c _ p q)
  have e:a^2*o+c^2*m=D^2*j:=by
   unfold m o D
   rw[add_pow_char _ _ 2]
   linear_combination a^2*c^2*l*CharTwo.two_eq_zero (R:=K[X])
  rw[e,natDegree_mul (pow_ne_zero 2 y) n,natDegree_pow,x] at h
  lia
 ·by_cases n:l=0
  ·rw[n,natDegree_zero];lia
  have h:=(t f g _ r s)
  have e:f^2*o+g^2*m=D^2*l:=by
   unfold m o D
   rw[add_pow_char _ _ 2]
   linear_combination f^2*g^2*j*CharTwo.two_eq_zero (R:=K[X])
  rw[e,natDegree_mul (pow_ne_zero 2 y) n,natDegree_pow,x] at h
  lia
end
section
variable (v:p.NO)
lemma hT1(z y x:K):
  p.r y*v.t*v.u z x+v.u z y*(p.r x*v.t)=p.r z*v.t*v.u y x:=by
 have t:=show gap (q:=q) z y*p.r x+gap (q:=q) z x*p.r y=gap (q:=q) y x*p.r z by
  unfold gap HE.Iu.r
  linear_combination (HE.x q z*p.r₀+HE.x q y*HE.x q x*p.r₁)*
   CharTwo.two_eq_zero (R:=K[X])
 unfold gap at t
 unfold HE.Iu.NO.u
 linear_combination v.V*v.t*t
variable {v}
lemma hHK(u:v.Equiv w){y:K}(a:y=u.z\/y∈u.V)(x:K):
  (j.h u.z^2*(p.r u.z*v.t)^6)*p.con w y (v.u y x) (p.r x*v.t)=
  (p.xh u.z*v.t^6*p.con w u.z (v.u u.z x) (p.r x*v.t))*(p.xh y*p.r y^4):=by
 rcases a with rfl|a
 ·unfold HE.Iu.xh
  ring
 have h:=u.pull y a (v.u u.z x) (p.r x*v.t)
 rw[hT1,p.b01] at h
 linear_combination h
lemma ltK(u:v.Equiv w){y x:K}(b:y=u.z\/y∈u.V)(a:x∈u.V):
  (p.xh x*p.r x^4)*p.con w y (v.u y x) (p.r x*v.t)=
  (p.xh y*p.r y^4)*((p.r x*v.t)^6*w.M0 x):=by
 have q:=(hHK u b x)
 have r:=(hHK u (Or.inr a) x)
 have c:v.u x x=0:=by
  unfold HE.Iu.NO.u
  rw[CharTwo.add_self_eq_zero,zero_mul]
 have z:p.con w x (v.u x x) (p.r x*v.t)=(p.r x*v.t)^6*w.M0 x:=by
  simp[c,HE.Iu.con]
 rw[z] at r
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (j.hn u.z u.hz.mem))
  (pow_ne_zero 6 (mul_ne_zero u.hz.rn v.tn)))
 linear_combination (p.xh x*p.r x^4)*q-(p.xh y*p.r y^4)*r
lemma hH5(u:v.Equiv w){y x:K}(c:y=u.z\/y∈u.V)(a:x∈u.V)
  (yn:p.Tt y)(f:(p.r y).natDegree=(p.r x).natDegree)
  (e:(j.h y).natDegree<=(j.h x).natDegree)(W:ℕ)(d:(w.M0 x).natDegree<=W):
  (p.con w y (v.u y x) (p.r x*v.t)).natDegree <=
   6*((p.r x).natDegree+v.t.natDegree)+W:=by
 by_cases n:p.con w y (v.u y x) (p.r x*v.t)=0
 ·simp[n]
 have h:=congrArg natDegree (ltK u c a)
 have rn:=(u.good x a).rn
 have hn:=j.hn _ (u.good x a).mem
 have b:p.xh x≠0:=mul_ne_zero hn rn
 have L:=h.le.trans (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
 rw[natDegree_mul (mul_ne_zero b (pow_ne_zero 4 rn)) n,natDegree_mul b (pow_ne_zero 4 rn),
  natDegree_pow,natDegree_pow,natDegree_pow,HE.Iu.xh,HE.Iu.xh,
  natDegree_mul hn rn,natDegree_mul (j.hn y yn.mem) yn.rn,natDegree_mul rn v.tn] at L
 lia
end
section
lemma hJy(u:v.Equiv w)(a:TD.ueG S 84 f.a){z:K}(g:z∈S):
  ∃ x∈u.V,∃ y∈u.V,z≠x/\z≠y/\x≠y/\(j.h z).natDegree<=(j.h x).natDegree /\
    (j.h z).natDegree<=(j.h y).natDegree:=by
 obtain⟨F,fd,fe⟩:=a (f.a z).natDegree
 have n:(f.a z).coeff (f.a z).natDegree≠0:=leadingCoeff_ne_zero.mpr (f.an z g)
 have m:F≠0:=by
  intro e
  exact n ((fe z g).trans (by rw[e,eval_zero]))
 have k:F.roots.toFinset.card<=84:=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans fd)
 let L:=u.V \ F.roots.toFinset
 have b(x:K)(hx:x∈L):(j.h z).natDegree<=(j.h x).natDegree:=by
  obtain⟨hv,hn⟩:=Finset.mem_sdiff.mp hx
  have mem:=(u.good x hv).mem
  have d:(f.a z).natDegree<=(f.a x).natDegree:=by
   by_contra! h
   apply hn
   rw[Multiset.mem_toFinset,mem_roots m]
   exact(fe x mem).symm.trans (coeff_eq_zero_of_natDegree_lt h)
  rw[j.ea _ g,j.ea _ mem,natDegree_mul (j.hn z g) j.an,natDegree_mul (j.hn x mem) j.an] at d
  lia
 have l:u.V.card<=L.card+84:=by
  have e:=Finset.card_sdiff_add_card_inter u.V F.roots.toFinset
  have c:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=u.V) (s₂:=F.roots.toFinset))).trans k
  unfold L
  lia
 have:=u.size
 have o:2<=(L.erase z).card:=by
   by_cases h:z∈L
   ·have:=Finset.card_erase_add_one h
    lia
   rw[Finset.erase_eq_of_notMem h]
   lia
 obtain⟨x,hx⟩:=Finset.card_pos.mp (by lia:0<(L.erase z).card)
 have:=Finset.card_erase_add_one hx
 obtain⟨y,hy⟩:=Finset.card_pos.mp (by lia:0<((L.erase z).erase x).card)
 obtain⟨yx,hy⟩:=Finset.mem_erase.mp hy
 obtain⟨yz,ly⟩:=Finset.mem_erase.mp hy
 obtain⟨xz,lx⟩:=Finset.mem_erase.mp hx
 exact⟨x,(Finset.mem_sdiff.mp lx).1,y,(Finset.mem_sdiff.mp ly).1,xz.symm,yz.symm,yx.symm,b x lx,b y ly⟩
lemma fwF(a:q=1\/q=2)(c:v.V≠0){x y:K}(b:x≠y):
  v.u x y≠0/\(v.u x y).natDegree=v.V.natDegree:=by
 change gap (q:=q) x y*v.V≠0/\(gap (q:=q) x y*v.V).natDegree=_
 exact⟨mul_ne_zero (bUt a b) c,by rw[natDegree_mul (bUt a b) c,dSZ,zero_add]⟩
end
section
lemma uvy(D:kA)(i:Fin 3):(Mi D i).natDegree+2*i.val*wY<=D.W_F:=by
 rw[Mi,ujX]
 have b:=D.ulA i
 have w:=D.hWF_lo
 have g:=i.isLt
 simp only[wY] at *
 lia
lemma f9v{z:K}(d:z∈S)(P Q:K[X]):
  j.h z*Q*P*p.form z P Q=Q*P*(f.a z*P^4+(f.H*f.b z)*P^2*Q^2+f.c z*Q^4):=by
 rw[j.ea _ d,p.br _ d,j.ec _ d]
 unfold HE.Iu.form HE.Pz
 ring
lemma hBx(u:v.Equiv w)(k:Pin f w g P Az)(L:q=1\/q=2)
  {z y:K}(h0:z=u.z\/z∈u.V)(n:y∈u.V)(zy:z≠y)
  (m:p.Tt z)(s:(p.r z).natDegree=(p.r y).natDegree)
  (M:v.V≠0)(J:(j.h z).natDegree<=(j.h y).natDegree)
  (h:safe v g z){e:ℕ}(G:SK v z=e)(T:0< e):
  ((p.r y*v.t)^2*w.M1 z+(v.u z y)^2*w.M2 z).natDegree+2*wY+e<=
   g.WF+2*((p.r z).natDegree+v.t.natDegree):=by
 have l(x:K)(hx:x∈S):(w.M0 x).natDegree<=g.WF:=by
  have d:=uvy (k.d x hx).D 0
  rw[k.m0 x hx]
  simpa only[Fin.val_zero,mul_zero,zero_mul,add_zero,(k.d x hx).weight] using d
 have Q:=mul_ne_zero (u.good y n).rn v.tn
 have O:(p.r y*v.t).natDegree=(p.r z).natDegree+v.t.natDegree:=by
  rw[natDegree_mul (u.good y n).rn v.tn,s]
 obtain⟨pn,d⟩:=fwF L M zy
 have N:(v.u z y).natDegree=(p.r z).natDegree+v.t.natDegree+wY+e:=by
  unfold SK at G
  lia
 have o:=hH5 u h0 n m s J g.WF (l y (u.good y n).mem)
 unfold HE.Iu.con at o
 rw[f9v m.mem,<-s] at o
 obtain⟨ad,bd⟩:=h
 have E:=(afM (k.d z m.mem).D).2.2
 have R:=(k.d z m.mem).D.hWF_lo
 rw[<-k.c,cost,(k.d z m.mem).weight] at E
 rw[(k.d z m.mem).weight] at R
 refine lrL pn Q N O (l z m.mem) (A:=f.a z) (B:=f.H*f.b z) (C:=f.c z) ?_ ?_ ?_ o
 all_goals simp only[wY] at *;lia
