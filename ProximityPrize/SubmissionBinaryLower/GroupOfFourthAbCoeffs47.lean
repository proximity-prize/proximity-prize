import ProximityPrize.SubmissionBinaryLower.AbCover60
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthAbCoeffs47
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
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}(s:f.TD)
section
end
section
def adR.eoR{s:f.TD}(g:s.adR)(U:Finset K):Prop:=
 ∀ M:Matrix (Fin 4) (Fin 4) K[X],(∀i,∃z∈U,M i=f.row z) ->
  ∀ B P:K[X],(∀z∈U,B∣f.b z)->(∀z∈U,P∣f.a z/\P^2∣f.b z)->g.t^2*(B*P^2)∣M.det
lemma id3(w:f.atD)(E:f.utM)(L:q=1\/q=2)(Q:10000000000<=S.card)
  (o:∀i,s.T i=0):
  (∃U:Finset K,∃sub:U⊆S,500000000<=U.card/\(f.restrict sub).aAR) \/
  ∃s':f.TD,∃g:s'.adR,∃U⊆S,9000000000<=U.card/\g.eoR U:=by
 obtain⟨r,rf,rp⟩:=s.aij o
 obtain⟨d,k,dn,eq,du⟩:=r.hKn rf
 have n:d∣r.D:=⟨_,eq⟩
 obtain⟨U,sub,large,da⟩:=r.fNP rp L dn n du
 by_cases e:(f.restrict sub).aAR
 ·have:=(natDegree_le_of_dvd n r.dn).trans r.dd
  exact Or.inl ⟨U,sub,by omega,e⟩
 right
 obtain⟨A,an,rows⟩:=(f.restrict sub).cpd e
 have j (i:Fin 4):∃z∈S,A i=f.row z/\d∣f.a z:=by
  obtain⟨z,hz,g⟩:=rows i
  exact⟨z,sub hz,g,da z hz⟩
 have H:=r.fQo rp n du A j
 have m:=r.fNV A an (fun i=>by
  obtain⟨z,hz,g,_⟩:=j i
  exact⟨z,hz,g⟩) H
 let t:f.TD:=
  ⟨r.D*d,mul_ne_zero r.dn dn,m.1.1,m.1.2,fun i=>d*r.U i,fun i=>d*r.V i,
   fun i=>d*r.u i,fun i=>d*r.v i,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2,
   fun i=>by rw[r.ui];ring,fun i=>by rw[r.vi];ring⟩
 have N:t.D=(d*k)^2:=by change r.D*d=_;rw[eq];ring
 have O (i:Fin 2):t.T i=0:=by
  change (r.D*d*(d*r.u i)).derivative=0
  have h:(r.D*r.u i).derivative=0:=rf i
  rw[show r.D*d*(d*r.u i)=d^2*(r.D*r.u i) by ring,derivative_mul,
     RA,h,zero_mul,mul_zero,zero_add]
 have l (i:Fin 4):∃z∈S,A i=f.row z/\d∣f.a z/\f.roots52^2∣f.b z/\(1:K[X])∣f.a z:=by
  obtain⟨z,hz,e,u⟩:=j i
  exact⟨z,hz,e,u,(f.rootRows52 _ hz).2.1,one_dvd _⟩
 have c:=r.det_extra rp n du A (f.roots52^2) 1 rfl l (isCoprime_one_right)
 rw[one_pow,mul_one] at c
 have C:=ne_zero_of_dvd_ne_zero an c
 have y:=natDegree_le_of_dvd c an
 rw[natDegree_mul (left_ne_zero_of_mul C) (right_ne_zero_of_mul C),natDegree_pow,natDegree_pow] at y
 rw[show 2*(2*f.roots52.natDegree)=4*f.roots52.natDegree by omega] at y
 have x:=t.UD w (.inr E) A an (fun i=>by
  obtain⟨z,hz,g,_⟩:=j i
  exact⟨z,hz,g⟩) y
 obtain⟨g⟩:=t.uux x (d*k) N O
 have G:=(natDegree_le_of_dvd n r.dn).trans r.dd
 refine⟨t,g,U,sub,by omega,?_⟩
 intro M J B P b p
 rw[<-g.dn]
 refine r.lvu rp n du M B P ?_
 intro i
 obtain⟨z,hz,h⟩:=J i
 exact⟨z,sub hz,h,da z hz,b z hz,p z hz⟩
end
section
variable {F:Type*} [Field F] [CharP F 2]
lemma ueG.cMb{u:K->K[X]}{i:ℕ}{T:Finset K}(ι:K →+* F)(q:ueG S i u)(c:T⊆S)(r:T.Nonempty)
  (n:∀z∈T,u z≠0)(p:K[X]):
  ∃ U⊆T,T.card<=U.card+p.natDegree*i/\∀z∈U,∀w∈U,∀x∈(p.map ι).roots.toFinset,
   rootMultiplicity x ((u z).map ι)=rootMultiplicity x ((u w).map ι):=by
 have e (p:K[X]):(p.map ι).roots.toFinset.card<=p.natDegree:=by
  apply(Multiset.toFinset_card_le _).trans
  exact(card_roots' _).trans (natDegree_map ι).le
 let d (x:F)(z:K):=rootMultiplicity x ((u z).map ι)
 choose h hmem hmin using fun x:F=>Finset.exists_min_image T (d x) r
 let V (x:F):=T.filter fun z=>d x (h x)<d x z
 have o (x:F):(V x).card<=i:=by
  by_contra! m
  have s:V x⊆S:=(Finset.filter_subset _ _).trans c
  have k:d x (h x)+1<=d x (h x):=by
   apply(le_rootMultiplicity_iff (map_ne_zero (n _ (hmem x)))).mpr
   conv_rhs=>rw[q.interpolate s m _ (c (hmem x)),Polynomial.map_sum]
   apply Finset.dvd_sum
   intro z g
   rw[Polynomial.map_mul]
   exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff
    (map_ne_zero (n _ (Finset.mem_filter.mp g).1))).mp (Finset.mem_filter.mp g).2) _
  omega
 let A:=((p.map ι).roots.toFinset).biUnion V
 have j:A.card<=p.natDegree*i:=by
  apply Finset.card_biUnion_le.trans
  have b:=Finset.sum_le_card_nsmul ((p.map ι).roots.toFinset) (fun x=>(V x).card) i (fun x _=>o x)
  exact b.trans (Nat.mul_le_mul_right _ (e p))
 have l (w:K)(a:w∈T\A)(x:F)(f:x∈(p.map ι).roots.toFinset):d x w=d x (h x):=by
  obtain⟨a,hn⟩:=Finset.mem_sdiff.mp a
  exact le_antisymm (le_of_not_gt (fun t=>hn (Finset.mem_biUnion.mpr
   ⟨x,f,Finset.mem_filter.mpr ⟨a,t⟩⟩))) (hmin x w a)
 exact⟨T\A,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
  (Nat.add_le_add_left j _),fun z g w a x f=>(l z g x f).trans (l w a x f).symm⟩
lemma ueG.hIi{u:K->K[X]}{n:ℕ}{U:Finset K}
 (j:ueG S n u)(d:U⊆S)(l:U.Nonempty)(m:∀z∈U,u z≠0):
 ∃V⊆U,U.card<=V.card+n/\∀z∈V,∀w∈V,(u z).natDegree=(u w).natDegree:=by
 obtain⟨a,ha,mx⟩:=Finset.exists_max_image U (fun z=>(u z).natDegree) l
 obtain⟨P,pd,eq⟩:=j (u a).natDegree
 have o:P≠0:=by
  intro h
  have g:=eq a (d ha)
  rw[coeff_natDegree,h,eval_zero] at g
  exact leadingCoeff_ne_zero.mpr (m a ha) g
 have e:P.roots.toFinset.card<=n:=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans pd)
 have b (z:K)(f:z∈U\P.roots.toFinset):(u z).natDegree=(u a).natDegree:=by
  obtain⟨h,r⟩:=Finset.mem_sdiff.mp f
  refine le_antisymm (mx z h) (le_of_not_gt ?_)
  intro c
  apply r
  apply Multiset.mem_toFinset.mpr
  exact(mem_roots o).mpr (show P.eval z=0 from
   (eq z (d h)).symm.trans (coeff_eq_zero_of_natDegree_lt c))
 exact⟨U\P.roots.toFinset,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
  (Nat.add_le_add_left e _),fun z f w k=>(b z f).trans (b w k).symm⟩
lemma mmq(m:ueG S 84 f.a)(o:ueG S 84 (fun z=>f.H*f.b z))
  (j:∀z∈S,f.b z≠0)(r:∀z∈S,(f.a z*(f.H*f.b z)).derivative≠0)
  {U:Finset K}(d:U⊆S)(t:9000000000<=U.card)
  (i:K→+*F)(A:K[X])(s:A.natDegree<=5000000):
  ∃W⊆U,3000000252<=W.card/\∀z∈W,∀w∈W,∀x:F,0< v4 i x A ->
   v4 i x (f.a z)=v4 i x (f.a w)/\v4 i x (f.b z)=v4 i x (f.b w) /\
   v4 i x ((f.a z*(f.H*f.b z)).derivative)=v4 i x ((f.a w*(f.H*f.b w)).derivative):=by
 obtain⟨V,vu,vc,va⟩:=m.cMb i d (Finset.card_pos.mp (by omega))
   (fun z c=>f.an z (d c)) A
 have g:=vu.trans d
 obtain⟨T,tv,tc,tb⟩:=o.cMb i g (Finset.card_pos.mp (by omega))
   (fun z c=>mul_ne_zero f.hn (j z (g c))) A
 have p:=tv.trans g
 obtain⟨W,wt,wc,wq⟩:=(m.mul o).deriv.cMb i p (Finset.card_pos.mp (by omega))
   (fun z c=>r z (p c)) A
 have h:=wt.trans tv
 have q:=h.trans g
 refine⟨W,h.trans vu,by omega,?_⟩
 intro z c w e x l
 have k:x∈(A.map i).roots.toFinset:=by
  apply Multiset.mem_toFinset.mpr
  by_contra n
  change 0<(rootMultiplicity x (A.map i):ℤ) at l
  rw[<-count_roots,Multiset.count_eq_zero.mpr n] at l
  omega
 have b:v4 i x (f.H*f.b z)=v4 i x (f.H*f.b w):=
  congrArg (fun n:ℕ=>(n:ℤ)) (tb z (wt c) w (wt e) x k)
 rw[Kh i x f.hn (j z (q c)),Kh i x f.hn (j w (q e))] at b
 exact⟨congrArg (fun n:ℕ=>(n:ℤ)) (va z (h c) w (h e) x k),add_left_cancel b,
   congrArg (fun n:ℕ=>(n:ℤ)) (wq z c w e x k)⟩
end
end TD
end
end ubr
end
section
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}{f:ubr S q}
noncomputable section
namespace TD
variable {s:f.TD}
namespace adR
variable (g:s.adR){r:f.abH}(p:age (s:=s) r)
open ucb
section
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F](i:K →+* F)
lemma gcj(x:F)(a:K[X])(c:a≠0):v4 i x a<=a.natDegree:=by
 have b:=natDegree_le_of_dvd (pow_rootMultiplicity_dvd (a.map i) x) (aMI i c)
 rw[natDegree_pow,natDegree_X_sub_C,mul_one,natDegree_map] at b
 exact Int.ofNat_le.mpr b
lemma lO0(W:Finset K)(k:W⊆S)(t:85<=W.card)
  (s:ueG S 84 (fun z=>f.H*f.b z))(o:∀z∈S,f.b z≠0)
  (T:K[X])(m:T≠0)
  (c:∀z∈W,∀w∈W,∀x:F,0< v4 i x T->v4 i x (f.b z)=v4 i x (f.b w)):
  ∃ B:K[X],B≠0/\(∀z∈S,B∣f.b z) /\
   ∀z∈W,∀x:F,0< v4 i x T->v4 i x (f.b z)<=v4 i x B:=by
 obtain⟨y,hy⟩:=Finset.card_pos.mp (show 0< W.card by omega)
 let B:=EuclideanDomain.gcd (f.b y) (T^382597)
 have j:=o y (k hy)
 have n:B≠0:=fun h=>j (EuclideanDomain.gcd_eq_zero_iff.mp h).1
 have q:B∣f.b y:=EuclideanDomain.gcd_dvd_left _ _
 have p:∀z∈W,B∣f.b z:=by
  intro z l
  apply utX i n
  intro x _
  by_cases h:0< v4 i x T
  ·rw[c z l y hy x h]
   exact agM i x j q
  have d:B∣T^382597:=EuclideanDomain.gcd_dvd_right _ _
  have a:=agM i x (pow_ne_zero _ m) d
  rw[Qg i x m] at a
  have:=FM i x (f.b z)
  omega
 refine⟨B,n,?_,?_⟩
 ·intro z l
  apply(mul_dvd_mul_iff_left f.hn).mp
  have e:=s.interpolate k (by omega) z l
  rw[e]
  exact Finset.dvd_sum fun u r=>dvd_mul_of_dvd_right (mul_dvd_mul_left _ (p u r)) _
 intro z l x h
 rw[c z l y hy x h]
 have bd:=(gcj i x _ j).trans (Int.ofNat_le.mpr (f.bd y (k hy)))
 have g:GF i x B (v4 i x (f.b y)):=by
  rw[show B=_ from EuclideanDomain.gcd_eq_gcd_ab (f.b y) (T^382597)]
  exact(((a4 i x _).mul (PY i x _)).weaken (by omega)).add
   ((((a4 i x T).pow 382597).mul (PY i x _)).weaken (by omega))
 exact g n
end
section
private lemma lgW{d:K[X]}(A:Matrix (Fin 4) (Fin 4) K[X])
  (G:A.det≠0)(rows:∀ i,∃z∈S,A i=f.row z)
  (E:s.D*d∣A.det)(data:∀z∈S,ah5 g p z)(κ:ℕ)
  (O:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ):
  (s.D*d).natDegree+2*r.l.natDegree<=4*κ /\
  (∀ i,(d*s.U i).natDegree<=(2097148+4*κ)-2*r.l.natDegree) /\
  (∀ i,(d*s.V i).natDegree+2*r.l.natDegree<=(4194300+4*κ)):=by
 choose z hz e using rows
 have F:=O _ (hz 0)
 have kl:r.l.natDegree<=κ:=by omega
 let L:=r.l.natDegree
 have ll:L<=122083:=(data _ (hz 0)).bIW.2.1
 let B:Fin 4->K[X]:=fun i=>f.c (z i)
 let W:Fin 4->ℕ:= ![κ-L,κ-L,κ,κ]
 have hn:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn ah5.low,UZ] at hn
 have n:f.H.natDegree+L=2097152:=hn
 have o (i:Fin 4):(f.a (z i)).natDegree+L<=κ /\
   (f.b (z i)).natDegree<=κ/\(B i).natDegree+L<=(4194300+κ):=by
  let y:=data (z i) (hz i)
  have pr:cost y.D+r.l.natDegree=κ:=O _ (hz i)
  have sh:=y.w.cap.short
  rw[<-y.lh] at sh
  have v:=(y.w.u4d y.unpaid).2.2.2.2.1
  have P:=congrArg natDegree y.b
  rw[natDegree_mul f.hn y.aDh] at P
  obtain⟨ta,tb,tc⟩:=afM y.D
  norm_num[wY] at ta tb tc
  unfold B L
  rw[y.a,y.q0]
  omega
 have k (i j:Fin 4):(A i j).natDegree<=W j:=by
  rw[e]
  have x (n:ℕ){p:K[X]}:(C ((z i)^q)^n*p).natDegree<=p.natDegree:=by
   apply natDegree_mul_le.trans
   rw[<-map_pow,natDegree_C,zero_add]
  obtain⟨a,b,_⟩:=o i
  have J:(f.a (z i)).natDegree<=κ-L:=by omega
  fin_cases j
  ·exact J
  ·exact(x 4).trans J
  ·exact b
  ·exact(x 2).trans b
 have Q (j:Fin 4):(A.cramer B j).natDegree+(if j.val<2 then 2 else 3)*L<=(4194300+4*κ):=by
  rw[Matrix.cramer_apply]
  have q0:=a2b (A.updateCol j B) (fun u=>if u=j then (4194300+κ)-L else W u) (by
   intro i l
   by_cases h:l=j
   ·subst l
    rw[ite_eq_left rfl,Matrix.updateCol_self]
    have:=(o i).2.2
    omega
   rw[ite_eq_right h,Matrix.updateCol_ne h]
   exact k i l)
  rw[Fin.sum_univ_four] at q0
  fin_cases j<;>norm_num[W] at q0 ⊢<;>omega
 have m (i:Fin 4):A i ⬝ᵥ s.aKa=s.D*B i:=by rw[e];exact s.eyI _ (hz i)
 have c:=a2b A W k
 rw[Fin.sum_univ_four] at c
 have T:=(natDegree_le_of_dvd E G).trans c
 have R:(s.D*d).natDegree+2*L<=4*κ:=by norm_num[W] at T;omega
 obtain⟨u,ue⟩:=E
 have un:u≠0:=by intro h;rw[ue,h,mul_zero] at G;exact G rfl
 have t (j:Fin 4):(d*s.aKa j).natDegree+(if j.val<2 then 2 else 3)*L<=(4194300+4*κ):=by
  have g:=u1r A B s.aKa s.D m j
  rw[ue,mul_assoc s.D,mul_assoc s.D] at g
  have g:=mul_left_cancel₀ s.dn g
  have M:=Q j
  rw[<-g,show d*u*s.aKa j=u*(d*s.aKa j) by ring] at M
  by_cases h:d*s.aKa j=0
  ·rw[h,natDegree_zero];split<;>omega
  rw[natDegree_mul un h] at M
  omega
 have low (p:K[X])(h:(d*(f.H*p)).natDegree+3*L<=(4194300+4*κ)):
    (d*p).natDegree<=(2097148+4*κ)-2*L:=by
  by_cases N:d*p=0
  ·simp[N]
  rw[mul_left_comm,natDegree_mul f.hn N] at h
  omega
 refine⟨R,?_,?_⟩
 ·intro i;fin_cases i
  ·exact low _ (t 2)
  ·exact low _ (t 3)
 ·intro i;fin_cases i
  ·exact t 0
  ·exact t 1
include g in
lemma m0V(data:∀z∈S,ah5 g p z)(κ:ℕ)(n:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ)(U:Finset K)(c:U⊆S)(y:9000000000<=U.card)
  (det:g.eoR U)(w:¬(f.restrict c).aAR)
  (B:K[X])(m:B≠0)(bd:∀M:Matrix (Fin 4) (Fin 4) K[X],(∀i,∃z∈U,M i=f.row z)->g.t^2*B∣M.det):
  2*(g.t.natDegree+r.l.natDegree)+B.natDegree<=4*κ/\2*B.natDegree+r.l.natDegree+2097156<=8*κ /\
  (∀ i,(B*s.V i).natDegree+2*r.l.natDegree<=(4194300+4*κ)) /\
  ∀z:K,2*(g.nz z).natDegree+B.natDegree+2*r.l.natDegree<=(2097148+4*κ):=by
 obtain⟨A,an,row⟩:=(f.restrict c).cpd w
 have k:∀i,∃z∈U,A i=f.row z:=by
  intro i;obtain⟨z,h,e⟩:=row i;exact⟨z,h,e⟩
 have d:=bd A k
 rw[<-g.dn] at d
 obtain⟨dv,du,db⟩:=lgW g p _ an (fun j=>by
  obtain⟨z,h,e⟩:=k j;exact⟨z,c h,e⟩) d data κ n
 have t:=dv
 rw[g.dn,natDegree_mul (pow_ne_zero _ g.tn) m,natDegree_pow] at t
 have G:=r.ld
 obtain⟨z0,hz0⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 have E:=n z0 (c hz0)
 refine⟨by omega,?_,db,?_⟩
 ·have o:∃i,s.W i≠0:=by
   by_contra! h
   obtain⟨z,hz⟩:=Finset.card_pos.mp (show 0< U.card by omega)
   exact hUz (g:=g) z (c hz) (by simp[wz,part,h])
  obtain⟨i,hi⟩:=o
  have e:B^2*f.H^3*s.W i=(B*s.U i)^2+s.D*B*(B*s.V i):=by
   linear_combination B^2*s.cjp i
  have x:=du i
  have a:=natDegree_add_le ((B*s.U i)^2) (s.D*B*(B*s.V i))
  rw[<-e,natDegree_mul (mul_ne_zero (pow_ne_zero _ m) (pow_ne_zero _ f.hn)) hi,
   natDegree_mul (pow_ne_zero _ m) (pow_ne_zero _ f.hn),natDegree_pow,natDegree_pow,natDegree_pow] at a
  have b:=natDegree_mul_le (p:=s.D*B) (q:=B*s.V i)
  have v:=db i
  have hn:=congrArg natDegree r.hl
  rw[natDegree_mul f.hn ah5.low,UZ] at hn
  clear*-x a b v hn dv
  omega
 ·intro z
  have d:B*(g.nz z)^2=part (fun i=>B*s.U i) (C (z^q)^2):=by rw[<-g.cY8,part,part];ring
  have u:=bO1 du (z^q) 2
  by_cases h:g.nz z=0
  ·rw[h,natDegree_zero];omega
  rw[<-d,natDegree_mul m (pow_ne_zero _ h),natDegree_pow] at u;omega
namespace age
variable (B:K[X])(κ:ℕ)(bn0:B≠0)(db:∀ i,(B*s.V i).natDegree+2*r.l.natDegree<=(4194300+4*κ))
include g bn0 db
lemma lhb(i:Fin 2)(f:p.A i≠0):
  2*2097152+4*(p.A i).natDegree+B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+(4194300+4*κ):=by
 have E:=g.wp r i
 rw[p.eq,show jF^3*(p.A i^4+jF*p.B i^4)=
   (jF^2*jF)*p.A i^4+(jF*p.B i)^4 by ring] at E
 have e:=congrArg derivative E
 rw[derivative_add,ufG,add_zero,derivative_mul,ufG,mul_zero,
  add_zero,derivative_mul,RA,zero_mul,zero_add,derivative_add,
  ufG,zero_add,ue4.1] at e
 have n:=C_ne_zero.mpr ue4.2.1
 have d:=congrArg natDegree e
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ aat) n) (pow_ne_zero _ f),
  natDegree_mul (pow_ne_zero _ aat) n,natDegree_pow,natDegree_pow,
  natDegree_C,UZ] at d
 have h:=natDegree_derivative_le (g.t^2*r.l^4*s.V i)
 have a:=natDegree_mul_le (p:=g.t^2*r.l^4) (q:=s.V i)
 have b:=natDegree_mul_le (p:=g.t^2) (q:=r.l^4)
 rw[natDegree_pow,natDegree_pow] at b
 have c:=r.ld
 have v:=db i
 have j:s.V i≠0:=by
  intro k
  rw[k,mul_zero,map_zero,natDegree_zero] at d
  omega
 rw[natDegree_mul bn0 j] at v
 omega
lemma dhz(i:Fin 2)(a:p.B i≠0):
  4*(p.B i).natDegree+2097156+B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
 have b:(r.l*s.W i).natDegree<=725060:=by
  have:=g.W60 r i
  exact natDegree_mul_le.trans (by omega)
 have h:=cRf _ _ _ (p.eq i) b a
 have e:=p.lhb g B κ bn0 db i h.1
 omega
lemma cEk{z:K}(y:ah5 g p z):
  4*(p.BB z).natDegree+2097156+B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
 have a:2097156+B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
  by_contra! h
  have e (i:Fin 2):p.B i=0:=by
   by_contra n
   have:=p.dhz g B κ bn0 db i n
   omega
  apply y.bb
  simp[BB,part,e]
 have c (i:Fin 2):4*(p.B i).natDegree+2097156+B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
  by_cases v:p.B i=0
  ·rw[v,natDegree_zero];exact a
  ·exact p.dhz g B κ bn0 db i v
 have b:=natDegree_add_le (p.B 0) (C (z^q)*p.B 1)
 have t:=natDegree_mul_le (p:=C (z^q)) (q:=p.B 1)
 rw[natDegree_C] at t
 have d:=c 0
 have f:=c 1
 unfold BB part
 omega
end age
end
section
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F](i:K →+* F)
structure Batch (g:s.adR)(p:age (s:=s) r)(i:K→+*F) where
 W:Finset K
 card:3000000000<=W.card
 row:∀z∈W,ah5 g p z
 k:bnT
 y:K
 hy:y∈S
 T:K[X]
 sp:T=jF*g.t*p.FF y
 sameA:∀z∈W,∀w∈W,∀x:F,0< v4 i x T->v4 i x (f.a z)=v4 i x (f.a w)
 abl:∀z∈W,∀w∈W,∀x:F,0< v4 i x T ->
  v4 i x (f.b z)=v4 i x (f.b w) /\
  v4 i x (f.a z*(f.H*f.b z)).derivative=v4 i x (f.a w*(f.H*f.b w)).derivative
 B:K[X]
 bn:B≠0
 bv:∀z∈W,∀x:F,0< v4 i x T->v4 i x (f.b z)<=v4 i x B
 κ:ℕ
 orders:∀z,∀h:z∈W,∀w,∀hw:w∈W,(row z h).D.k=(row w hw).D.k
 sameκ:∀z,∀h:z∈W,cost (row z h).D+r.l.natDegree=κ
 cap:2*(g.t.natDegree+r.l.natDegree)+B.natDegree<=4*κ
 bc:2*B.natDegree+r.l.natDegree+2097156<=8*κ
 vd:∀ i,(B*s.V i).natDegree+2*r.l.natDegree<=4194300+4*κ
 ud:∀z:K,2*(g.nz z).natDegree+B.natDegree+2*r.l.natDegree<=2097148+4*κ
 uig:∀z,∀hz:z∈W,∀x:F,0<v4 i x T ->
  v4 i x (f.b z)+2*v4 i x (loc (DF.ueZ (row z hz).D))<=v4 i x B
 det60:∀ M:Matrix (Fin 4) (Fin 4) K[X],(∀i,∃z∈W,M i=f.row z)->g.t^2*B∣M.det
 stable68:∀z∈W,∀w∈W,(f.b z).natDegree=(f.b w).natDegree/\
   (f.a z*(f.H*f.b z)).derivative.natDegree=(f.a w*(f.H*f.b w)).derivative.natDegree
 pa73:ueG S 84 f.a
 pb73:ueG S 84 (fun z=>f.H*f.b z)
 commonB73:∀x:F,(∀z∈S,f.b z≠0->0<v4 i x (f.b z))->0<v4 i x B
include g p in
lemma lhZ(U:Finset K)(o:U⊆S)(hs:9000000000<=U.card)
  (det:g.eoR U)(nf:¬(f.restrict o).aAR)
  (R:ueG S 84 f.a)(N:ueG S 84 (fun z=>f.H*f.b z))
  (data:∀z∈S,ah5 g p z)(κ:ℕ)
  (st:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ)
  (L:∀z,∀h:z∈S,∀w,∀s:w∈S,(data z h).D.k=(data w s).D.k):Nonempty (Batch g p i):=by
 obtain⟨y,sy⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 have A:=o sy
 let T:=jF*g.t*p.FF y
 have tn:T≠0:=mul_ne_zero (mul_ne_zero aat g.tn) (p.fn g _ A)
 have td:T.natDegree<=4000000:=by
  have d:=natDegree_mul_le (p:=jF) (q:=g.t)
  rw[UZ] at d
  have q:=p.fdz g (data y A)
  have t:=g.td
  exact natDegree_mul_le.trans (by omega)
 have E (z:K)(h:z∈S):=(data z h).aDh
 have qn (z:K)(h:z∈S):(f.a z*(f.H*f.b z)).derivative≠0:=by
  rw[<-(data z h).qeq];exact pow_ne_zero _ (data z h).qn
 let J:=T*f.b y
 have wa:J≠0:=mul_ne_zero tn (E y A)
 have V:J.natDegree<=5000000:=by
  have:=f.bd y A
  exact natDegree_mul_le.trans (by omega)
 have u (x:F)(h:0<v4 i x T):0<v4 i x J:=by
  unfold J
  rw[Kh i x tn (E y A)]
  have:=FM i x (f.b y)
  omega
 obtain⟨U₀,s₀,c₀,e₀⟩:=mmq R N E qn o hs i J V
 obtain⟨U₁,s₁,c₁,e₁⟩:=N.hIi (s₀.trans o) (Finset.card_pos.mp (by omega))
   (fun z c=>mul_ne_zero f.hn (E z (o (s₀ c))))
 obtain⟨W,s₂,c₂,e₂⟩:=(R.mul N).deriv.hIi (s₁.trans (s₀.trans o))
   (Finset.card_pos.mp (by omega)) (fun z c=>qn z (o (s₀ (s₁ c))))
 have sw:=s₂.trans (s₁.trans s₀)
 have e:=fun z (c:z∈W) w (s:w∈W)=>e₀ z (s₁ (s₂ c)) w (s₁ (s₂ s))
 have G:=sw.trans o
 obtain⟨B,n,d,v⟩:=lO0 i W G (by omega) N E J wa
  (fun z c w s x Q=>(e z c w s x Q).2.1)
 let P:=loc (DF.ueZ (data y A).D)
 have C (z:K)(c:z∈S):loc (DF.ueZ (data z c).D)=P:=by
  unfold P DF.ueZ
  rw[L z c y A]
 have dd (M:Matrix (Fin 4) (Fin 4) K[X])(h:∀i,∃z∈U,M i=f.row z):g.t^2*(B*P^2)∣M.det:=by
  refine det M h B P (fun z c=>d z (o c)) ?_
  intro z c
  rw[<-C z (o c)]
  exact(data z (o c)).m03
 have O:P≠0:=Ox _
 have bp:=mul_ne_zero n (pow_ne_zero 2 O)
 obtain⟨cap,bc,vd,ud⟩:=g.m0V p data κ st U o hs det nf _ bp dd
 obtain⟨k⟩:=jUc
 refine⟨⟨W,by omega,fun z c=>data z (G c),k,y,A,T,rfl,?_,?_,B*P^2,bp,?_,κ,fun z c w s=>L z (G c) w (G s),fun z c=>st z (G c),cap,bc,vd,ud,?_,?_,?_,R,N,?_⟩⟩
 ·exact fun z c w s x Q=>(e z c w s x (u x Q)).1
 ·exact fun z c w s x Q=>(e z c w s x (u x Q)).2
 ·intro z c x ht
  rw[Kh i x n (pow_ne_zero _ O)]
  exact(v z c x (u x ht)).trans (le_add_of_nonneg_right (FM ..))
 ·intro z c x ht
  rw[C,Kh i x n (pow_ne_zero _ O),Qg i x O]
  have:=v z c x (u x ht);omega
 ·intro M h
  apply dd
  intro j
  obtain⟨z,c,m⟩:=h j
  exact⟨z,sw c,m⟩
 ·intro z c w s
  have d:(f.H*f.b z).natDegree=(f.H*f.b w).natDegree:=e₁ z (s₂ c) w (s₂ s)
  rw[natDegree_mul f.hn (E _ (G c)),natDegree_mul f.hn (E _ (G s))] at d
  exact⟨Nat.add_left_cancel d,e₂ z c w s⟩
 ·intro x h
  have ht:0<v4 i x J:=by
   unfold J
   rw[Kh i x tn (E y A)]
   have:=h y A (E y A)
   have:=FM i x T
   omega
  obtain⟨z,c⟩:=Finset.card_pos.mp (show 0<W.card by omega)
  have wb:=v z c x ht
  have:=h z (G c) (E z (G c))
  rw[Kh i x n (pow_ne_zero _ O)]
  have:=FM i x (P^2)
  omega
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}(b:Batch g p i)
def u(z:K):=if h:z∈b.W then (b.row z h).u b.k else 0
def β(z:K):=if h:z∈b.W then (b.row z h).β else 0
def m(z:K):=if h:z∈b.W then (b.row z h).m else 0
def A(z:K):=if h:z∈b.W then (b.row z h).A else 0
lemma sub:b.W⊆S:=fun _ h=>(b.row _ h).hz
lemma ue{z:K}(h:z∈b.W):b.u z=(b.row z h).u b.k:=dif_pos h
lemma βe{z:K}(h:z∈b.W):b.β z=(b.row z h).β:=dif_pos h
lemma me{z:K}(h:z∈b.W):b.m z=(b.row z h).m:=dif_pos h
lemma ae{z:K}(h:z∈b.W):b.A z=(b.row z h).A:=dif_pos h
lemma udg{z:K}(h:z∈b.W):(b.u z).natDegree<=135264:=by
 rw[b.ue h];exact((b.row z h).dLG b.k).1
lemma βdg{z:K}(h:z∈b.W):(b.β z).natDegree<=135264:=by
 rw[b.βe h];exact((b.row z h).dLG b.k).2.1
lemma βn{z:K}(h:z∈b.W):b.β z≠0:=by rw[b.βe h];exact(b.row z h).bn
lemma mn{z:K}(h:z∈b.W):b.m z≠0:=by rw[b.me h];exact(b.row z h).mn
lemma uty(z:K)(a:z∈b.W):
  1000*(b.κ:ℤ)+275*(r.l.natDegree:ℤ)<=319678000+1200*(b.row z a).D.n3:=by
 have h:=(b.row z a).w.wr72
 rw[<-(b.row z a).lh] at h
 have c:=b.sameκ z a
 omega
lemma bM1(z:K)(c:z∈b.W):
  Measure (g.t.natDegree+r.l.natDegree) b.B.natDegree (b.row z c).J.natDegree
   (b.row z c).Δ.natDegree (aoO (b.row z c).σ) (b.β z).natDegree
   (b.row z c).E.natDegree (p.BB z).natDegree b.κ r.l.natDegree (b.row z c).D.n3:=by
 let v:=b.row z c
 have d:=(v.u7Z b.k).1
 have l:=v.EV b.k (b.ud z)
 have k:=p.cEk g b.B b.κ b.bn b.vd v
 have a:=b.βdg c
 rw[b.βe c] at a
 rw[b.βe c]
 have o:cost v.D+r.l.natDegree=b.κ:=b.sameκ z c
 have raw:=v.w.cap.raw
 have n:=v.w.cap.short
 have h:=v.w.width63
 rw[<-v.lh] at h
 have m:=v.w.cap.syz
 have high:=v.w.cap.high
 have y:=v.w.hDD
 have s:=v.bIW
 change Measure _ _ v.J.natDegree v.Δ.natDegree (aoO v.σ) v.β.natDegree v.E.natDegree _ _ _ v.D.n3
 rw[<-v.lh] at n y m raw
 rw[<-v.dd2,natDegree_pow] at m raw
 change (3:ℤ)*v.D.n3<=v.E.natDegree at high
 constructor
 ·omega
 ·exact_mod_cast b.cap
 ·exact_mod_cast b.bc
 ·omega
 ·exact_mod_cast a
 ·exact_mod_cast k
 ·rw[o] at l
  exact_mod_cast l
 ·have q:=v.unpaid
  unfold uwT at q
  have f:(sY.denominator (v.D.gj 2)).natDegree<=cost v.D:=by
   have g:=DF.unP _ v.D.GV;have a:=(afM v.D).1;omega
  have e:(loc (low v.D)).natDegree=v.D.n0+v.D.n1:=by rw[ada,awS]
  have x:(cost v.D:ℤ)=(v.D.W_F:ℤ)-5242874:=by
   have low:=v.D.hWF_lo
   change 5242875<=v.D.W_F+1 at low
   change ((v.D.W_F+1-5242875:ℕ):ℤ)=(v.D.W_F:ℤ)-5242874
   omega
  have j:r.l.natDegree=v.D.n0+v.D.n1:=by rw[v.lh,e]
  clear*-o n h high m s q f x j
  omega
 ·omega
 ·unfold ah5.E
  omega
 ·have u:=(v.u7Z b.k).2
  omega
end Batch
end
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}(b:Batch g p i)
section
lemma hC8{z w:K}(f:z∈b.W)(a:w∈b.W)(x:F)
  (m:0< v4 i x b.T):
  2*v4 i x (b.row z f).Δ+5*v4 i x (loc (DF.ueZ (b.row z f).D))<=4*v4 i x (b.A w)+v4 i x b.B:=by
 let y:=b.row z f
 have p:=(b.row w a).vqa i x
 rw[<-b.ae a] at p
 have d:=agM i x y.qn y.qd
 have s:=(b.abl z f w a x m).2
 rw[<-y.qeq,Qg i x y.qn] at s
 have u:=FM i x r.l
 have v:=FM i x (b.row w a).E
 have e:=b.bv w a x m
 change 2*v4 i x y.Δ+5*v4 i x (loc (DF.ueZ y.D))<=_
 have q:v4 i x y.Δ+v4 i x (loc (DF.ueZ y.D))<=v4 i x y.Q:=by
  by_cases h:0<v4 i x (loc (DF.ueZ y.D))
  ·rw[(DF.ukH i x h).2]
   exact y.w.hDn i x h
  omega
 by_cases n:0<v4 i x (loc (DF.ueZ y.D))
 ·have abl:DF.ueZ y.D=DF.ueZ (b.row w a).D:=by
   unfold DF.ueZ
   rw[show y.D.k=(b.row w a).D.k from b.orders z f w a]
  have g:=n
  rw[abl] at g
  have j:=((b.row w a).w.eiY i x (b.row w a).c g).1
  have o:=FM i x (loc (off (b.row w a).σ))
  have t:=(DF.ukH i x n).2
  change _<=v4 i x (b.row w a).E at j
  omega
 omega
lemma inside{z w:K}(a:z∈b.W)(d:w∈b.W)(x:F)
  (c:0< v4 i x b.T):
  2*v4 i x (b.row z a).Δ<=4*v4 i x (b.A w)+v4 i x b.B:=by
 have:=b.hC8 a d x c
 have:=FM i x (loc (DF.ueZ (b.row z a).D))
 omega
lemma outside{z:K}(c:z∈b.W)(x:F)(j:v4 i x b.T=0):
  4*v4 i x (b.row z c).Δ+2*v4 i x (b.row z c).J<=8*v4 i x (p.BB z)+3*v4 i x (b.row z c).E+2*v4 i x (DF.akY (f.a z)):=by
 have n:=p.fn g _ b.hy
 have m:=p.fn g _ (b.sub c)
 have k:=FM i x (p.FF b.y)
 have t:=FM i x g.t
 have u:=FM i x jF
 rw[b.sp,Kh i x (mul_ne_zero aat g.tn) n,Kh i x aat g.tn] at j
 have d:=(b.row z c).fze i x (by omega) (by omega) m
 have h:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have e:=agM i x (mul_ne_zero n (b.row z c).bb) h
 rw[Kh i x n (b.row z c).bb] at e
 omega
lemma uuz{z:K}(a:z∈b.W)(x:F):
  let T:=v4 i x (loc (DF.ueZ (b.row z a).D))
  T<=v4 i x jF/\3*T<=v4 i x (b.row z a).E:=by
 let y:=b.row z a
 change v4 i x (loc (DF.ueZ y.D))<=_/\3*v4 i x (loc (DF.ueZ y.D))<=v4 i x y.w.E
 by_cases h:0< v4 i x (loc (DF.ueZ y.D))
 ·have:=DF.ukH i x h
  have:=y.w.eiY i x y.c h
  have:=FM i x (loc (off y.σ))
  omega
 have:=FM i x jF
 have:=FM i x y.w.E
 omega
lemma u9A{z:K}(d:z∈b.W)(x:F)(h:0<v4 i x b.T)
  (a:0<v4 i x (loc (DF.ueZ (b.row z d).D))):
  2<=v4 i x (f.b z)/\(v4 i x (b.row z d).E=3->3<=v4 i x (f.b z)):=by
 let y:=b.row z d
 have g:=(y.w.u9E i x a).2.1
 rw[<-y.b,Kh i x f.hn y.aDh] at g
 have l:=DF.bxM i x a
 rw[<-y.lh] at l
 have hl:=congrArg (v4 i x) r.hl
 rw[Kh i x f.hn (ah5.low (r:=r))] at hl
 have:=DF.ukH i x a
 have:=b.bv z d x h
 refine⟨by omega,?_⟩
 intro e
 have m:=((y.w.eiY i x y.c a).2 e).2
 have:=y.vmn i x
 have:=y.vmb i x
 change v4 i x y.E=3 at e
 omega
lemma cpg{z w:K}(g:z∈b.W)(d:w∈b.W)(x:F)
  (n:0<v4 i x (loc (DF.ueZ (b.row z g).D))):
  3<=v4 i x (b.row w d).E/\1<=v4 i x (b.A w)/\1<=v4 i x (b.β w):=by
 have e:DF.ueZ (b.row z g).D=DF.ueZ (b.row w d).D:=by
  unfold DF.ueZ
  rw[b.orders z g w d]
 rw[e] at n
 have k:3<=v4 i x (b.row w d).E:=by
  have:=b.uuz d x
  omega
 refine⟨k,?_⟩
 let y:=b.row w d
 rw[b.ae d,b.βe d]
 change 1<=v4 i x y.A/\1<=v4 i x y.β
 have j:=((PY i x (f.a w)).mul (a4 i x y.E)).deriv
 have m:y.β^4=(f.a w*y.E).derivative:=by
  rw[y.a,ah5.E,ah5.β,<-y.w.js,y.c.jj,<-pow_mul]
 rw[<-m] at j
 have h:=j (pow_ne_zero 4 y.bn)
 rw[Qg i x y.bn] at h
 have l:=a1B i x (pow_ne_zero 4 y.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.GV) y.w.en)
  (mul_ne_zero aat (pow_ne_zero _ y.bn)) y.c.a4
 rw[Qg i x y.an,Kh i x (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.GV) y.w.en,
   Kh i x (C_ne_zero.mpr y.w.mn) y.D.GV,aUp,Kh i x aat (pow_ne_zero _ y.bn),Qg i x y.bn] at l
 have:=FM i x (y.D.gj 2)
 have:=FM i x jF
 change 3<=v4 i x y.w.E at k
 change 0+v4 i x y.w.E-1<=_ at h
 norm_num at l h
 omega
end
end Batch
end adR
end TD
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}(s:f.TD)
namespace aU7
section
def DJ(q:ℕ)(u β:K->K[X])(z:K):Fin 4->K[X]:=
 ![u z,C (z^q)*u z,β z,C (z^q)*β z]
lemma bmr(a:q=1\/q=2){y z:K}(b:y≠z):IsUnit (C (y^q)-C (z^q)):=by
 have c:(C (y^q)-C (z^q))^2=Mt q y-Mt q z:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2,sub_eq_add_neg,CharTwo.neg_eq]
  rfl
 have h:=uoh a b
 rw[<-c,pow_two] at h
 exact isUnit_of_mul_isUnit_left h
private lemma cam(A:Matrix (Fin 4) (Fin 4) K[X])(i:Fin 4)(r:Fin 4->K[X]):
  (A.updateRow i r).det=(A.transpose.adjugate i) ⬝ᵥ r:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
lemma iDy(A:Matrix (Fin 4) (Fin 4) K[X])(i j:Fin 4)
  (b:∀ l k,(A l k).natDegree<=135264):
  (A.transpose.adjugate i j).natDegree<=467264:=by
 let a:Fin 4->K[X]:=fun k=>if j=k then 1 else 0
 have u:=cam A i a
 have w:A.transpose.adjugate i ⬝ᵥ a=A.transpose.adjugate i j:=by
  simp[dotProduct,a]
 rw[w] at u
 rw[<-u]
 rw[<- Matrix.det_transpose]
 apply(a2b _ (fun h=>if h=i then 0 else 135264) ?_).trans (by
  rw[Fin.sum_univ_four]
  fin_cases i<;>decide)
 intro l k
 rw[Matrix.transpose_apply]
 by_cases e:k=i
 ·subst k
  rw[Matrix.updateRow_self]
  unfold a
  split<;>simp
 rw[Matrix.updateRow_ne e,if_neg e]
 exact b _ _
def Kernel(q:ℕ)(S:Finset K)(u β:K->K[X]):Prop:=
 ∃a b c d:K[X],(a≠0\/b≠0\/c≠0\/d≠0)/\(a*d+b*c).natDegree<=934528 /\
  ∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)
private lemma update{u β:K->K[X]}(g:¬Kernel q S u β)
  (A:Matrix (Fin 4) (Fin 4) K[X])(b:A.det≠0)(i:Fin 4)
  (a:∀ l k,(A l k).natDegree<=135264):
  ∃ z∈S,(A.updateRow i (DJ q u β z)).det≠0:=by
 let L:=A.transpose.adjugate i
 have c:L 2≠0\/L 3≠0\/L 0≠0\/L 1≠0:=by
  by_contra! h
  apply b
  have e:=cam A i (A i)
  rw[Matrix.updateRow_eq_self] at e
  rw[e]
  change L ⬝ᵥ A i=0
  simp[dotProduct,Fin.sum_univ_four,h]
 by_contra! h
 apply g
 refine⟨L 2,L 3,L 0,L 1,c,?_,?_⟩
 ·have d (k:Fin 4):(L k).natDegree<=467264:=iDy A i k a
  exact(natDegree_add_le _ _).trans (max_le
   (natDegree_mul_le.trans (Nat.add_le_add (d 2) (d 1)))
   (natDegree_mul_le.trans (Nat.add_le_add (d 3) (d 0))))
 intro z f
 have e:=h z f
 rw[cam] at e
 change L ⬝ᵥ DJ q u β z=0 at e
 simp[dotProduct,Fin.sum_univ_four,DJ,-map_pow] at e
 linear_combination e-β z*(L 2+C (z^q)*L 3)*CharTwo.two_eq_zero (R:=K[X])
lemma lZI{u β:K->K[X]}(b:∀z∈S,(u z).natDegree<=135264)
  (bd:∀z∈S,(β z).natDegree<=135264)
  (det:∀ w:Fin 4->K,(∀i,w i∈S)->(Matrix.of fun i:Fin 4=>DJ q u β (w i)).det=0):
  Kernel q S u β:=by
 by_contra g
 have a (m:ℕ)(hm:m<=4):
   ∃ (A:Matrix (Fin 4) (Fin 4) K[X]),A.det≠0 /\
    (∀ l k,(A l k).natDegree<=135264)/\∀ i:Fin 4,i.val< m -> ∃ z∈S,A i=DJ q u β z:=by
  induction m with
  | zero =>
   refine⟨1,by rw[Matrix.det_one];exact one_ne_zero,?_,fun i d=>by omega⟩
   intro i j
   rw[Matrix.one_apply];split<;>simp
  | succ m ih =>
   obtain⟨A,an,ad,QZ⟩:=ih (by omega)
   let j:Fin 4:=⟨m,hm⟩
   obtain⟨z,hz,n⟩:=update g A an j ad
   refine⟨_,n,?_,?_⟩
   ·intro i k
    by_cases e:i=j
    ·subst i;rw[Matrix.updateRow_self]
     fin_cases k
     ·exact b z hz
     ·exact natDegree_mul_le.trans (by rw[natDegree_C,zero_add];exact b z hz)
     ·exact bd z hz
     ·exact natDegree_mul_le.trans (by rw[natDegree_C,zero_add];exact bd z hz)
    rw[Matrix.updateRow_ne e]
    exact ad _ _
   intro i d
   by_cases h:i=j
   ·subst i
    exact⟨z,hz,Matrix.updateRow_self⟩
   ·have f:i.val< m:=by
     have:i.val≠m:=fun e=>h (Fin.ext e)
     omega
    obtain⟨y,hy,e⟩:=QZ i f
    exact⟨y,hy,(Matrix.updateRow_ne h).trans e⟩
 obtain⟨A,n,_,e⟩:=a 4 le_rfl
 choose z hz ze using fun i:Fin 4=>e i i.isLt
 have c:A=Matrix.of fun i:Fin 4=>DJ q u β (z i):=by
  ext i j:2
  rw[ze i];rfl
 exact n (c.symm ▸ det z hz)
end
section
def Tt(q:ℕ)(S:Finset K)(u β:K->K[X])(k:ℕ):Prop:=
 ∃a b c d:K[X],a*d+b*c≠0/\(a*d+b*c).natDegree=k /\
  ∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)
def bOy(a b c d:K[X]):Prop:=
 ∀r:K[X],r∣a->r∣b->r∣c->r∣d->IsUnit r
lemma aij{u β:K->K[X]}{k:ℕ}(h:Tt q S u β k):
  ∃a b c d:K[X],a*d+b*c≠0/\(a*d+b*c).natDegree<=k/\bOy a b c d /\
   ∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b):=by
 have g:∃n,Tt q S u β n:=⟨k,h⟩
 obtain⟨a,b,c,d,ne,e,f⟩:=Nat.find_spec g
 refine⟨a,b,c,d,ne,e.le.trans (Nat.find_min' g h),?_,f⟩
 intro r s t v w
 obtain⟨A,ha⟩:=s
 obtain⟨B,hb⟩:=t
 obtain⟨C0,hc⟩:=v
 obtain⟨D0,hd⟩:=w
 have l:a*d+b*c=r^2*(A*D0+B*C0):=by rw[ha,hb,hc,hd];ring
 rw[l] at ne e
 have o:r≠0:=by intro n;simp[n] at ne
 have j:Tt q S u β (A*D0+B*C0).natDegree:=by
  refine⟨A,B,C0,D0,right_ne_zero_of_mul ne,rfl,?_⟩
  intro z x
  have m:=f z x
  rw[ha,hb,hc,hd] at m
  apply mul_left_cancel₀ o
  linear_combination m
 have p:=Nat.find_min' g j
 rw[natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),natDegree_pow] at e
 apply isUnit_iff_degree_eq_zero.mpr
 rw[degree_eq_natDegree o,show r.natDegree=0 by omega]
 rfl
lemma ctV(a b g x y:K[X])(d:IsUnit (x-y))
  (p:g∣a+x*b)(r:g∣a+y*b):g∣a/\g∣b:=by
 have t:g∣(x-y)*b:=by rw[show (x-y)*b=(a+x*b)-(a+y*b) by ring];exact dvd_sub p r
 have c:=d.dvd_mul_left.mp t
 exact⟨by simpa only[add_sub_cancel_right] using dvd_sub p (dvd_mul_of_dvd_right c x),c⟩
lemma eyl(x:q=1\/q=2)(S:Finset K){a b c d:K[X]}(v:a*d+b*c≠0)
  (H:bOy a b c d):
  ∃V⊆S,S.card<=V.card+(a*d+b*c).natDegree /\
   ∀z∈V,IsCoprime (a+C (z^q)*b) (c+C (z^q)*d):=by
 let A (z:K):=a+C (z^q)*b
 let D (z:K):=c+C (z^q)*d
 let G (z:K):=EuclideanDomain.gcd (A z) (D z)
 let E:=S.filter fun z => ¬IsCoprime (A z) (D z)
 have p (z:K):G z∣A z:=EuclideanDomain.gcd_dvd_left _ _
 have s (z:K):G z∣D z:=EuclideanDomain.gcd_dvd_right _ _
 have e (z:K):G z∣a*d+b*c:=by
  have f:a*d+b*c=A z*d+b*D z:=by
   unfold A D
   linear_combination -C (z^q)*b*d*CharTwo.two_eq_zero (R:=K[X])
  rw[f]
  exact dvd_add (dvd_mul_of_dvd_left (p _) _) (dvd_mul_of_dvd_right (s _) _)
 have y (z:K):G z≠0:=ne_zero_of_dvd_ne_zero v (e z)
 have m (z w:K)(ne:z≠w):IsCoprime (G z) (G w):=by
  let r:=EuclideanDomain.gcd (G z) (G w)
  have B:r∣G z:=EuclideanDomain.gcd_dvd_left _ _
  have k:r∣G w:=EuclideanDomain.gcd_dvd_right _ _
  obtain⟨ra,rb⟩:=ctV a b r _ _ (bmr x ne) (B.trans (p _)) (k.trans (p _))
  obtain⟨rc,rd⟩:=ctV c d r _ _ (bmr x ne) (B.trans (s _)) (k.trans (s _))
  exact EuclideanDomain.gcd_isUnit_iff.mp (H r ra rb rc rd)
 have u (z:K)(t:z∈E):1<=(G z).natDegree:=by
  by_contra! h
  apply(Finset.mem_filter.mp t).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (y z),show (G z).natDegree=0 by omega]
  rfl
 have o:(∏ z∈E,G z)∣a*d+b*c:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _=>e z)
  exact fun z _ w _ h=>m z w h
 have j:=natDegree_le_of_dvd o v
 rw[natDegree_prod _ _ (fun z _=>y z)] at j
 have g:=(Finset.sum_le_sum u).trans j
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at g
 refine⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) g)
 intro z t
 obtain⟨h,n⟩:=Finset.mem_sdiff.mp t
 exact by_contra fun l=>n (Finset.mem_filter.mpr ⟨h,l⟩)
end
end aU7
namespace aU7
lemma project{u β:K->K[X]}{a b c d:K[X]}
  (v:q=1\/q=2)(M:2600000000<=S.card)(J:∀z∈S,β z≠0)
  (n:a≠0\/b≠0\/c≠0\/d≠0)(zero:a*d+b*c=0)
  (s:∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)):
  ∃V⊆S,2590000000<=V.card/\∃A D:K[X],IsCoprime A D /\
    ∀z∈V,u z*D=β z*A:=by
 let E:=S.filter fun z=>c+C (z^q)*d=0
 have k:E.card<=1:=by
  refine Finset.card_le_one.mpr fun z f w h => ?_
  by_contra y
  obtain⟨xz,cz⟩:=Finset.mem_filter.mp f
  obtain⟨xw,cw⟩:=Finset.mem_filter.mp h
  have o (x:K)(hx:x∈S)(cx:c+C (x^q)*d=0):a+C (x^q)*b=0:=by
   have t:=s x hx
   rw[cx,mul_zero] at t
   exact(mul_eq_zero.mp t.symm).resolve_left (J x hx)
  have p:=ctV c d 0 _ _ (bmr v y) (zero_dvd_iff.mpr cz) (zero_dvd_iff.mpr cw)
  have l:=ctV a b 0 _ _ (bmr v y) (zero_dvd_iff.mpr (o _ xz cz))
   (zero_dvd_iff.mpr (o _ xw cw))
  simp only[zero_dvd_iff] at p l
  simp[l,p] at n
 let V:=S\E
 have L:S.card<=V.card+E.card:=Finset.card_le_card_sdiff_add_card
 have G (z:K)(f:z∈V):c+C (z^q)*d≠0:=by
  obtain⟨m,r⟩:=Finset.mem_sdiff.mp f
  exact fun e=>r (Finset.mem_filter.mpr ⟨m,e⟩)
 obtain⟨w,h⟩:=Finset.card_pos.mp (show 0< V.card by omega)
 obtain⟨g,A,D,gn,cp,ag,dg⟩ :=
  bcR (A:=a+C (w^q)*b) (B:=c+C (w^q)*d) (Or.inr (G w h))
 refine⟨V,Finset.sdiff_subset,by omega,A,D,cp,?_⟩
 intro z f
 have H:=(eq_neg_of_add_eq_zero_left zero).trans (CharTwo.neg_eq _)
 have j:=s z (Finset.mem_sdiff.mp f).1
 apply mul_left_cancel₀ gn
 rw[mul_left_comm g (u z),mul_left_comm g (β z),<-ag,<-dg]
 apply mul_left_cancel₀ (G z f)
 linear_combination (c+C (w^q)*d)*j+β z*(C (w^q)-C (z^q))*H
lemma scalar{a b u β:K[X]}(f:IsCoprime a b)(g:u*b=β*a)
  (k:β≠0)(q:∀e:K[X],e∣u->e∣β->e.natDegree<=64105):
  ∃m:K[X],m.natDegree<=64105/\u=m*a/\β=m*b/\∀D:K[X],D∣u->D∣β->D∣m:=by
 have x:b∣β:=f.symm.dvd_of_dvd_mul_right ⟨u,by rw[mul_comm b,g]⟩
 obtain⟨m,e⟩:=x
 have j:b≠0:=by intro n;exact k (by rw[e,n,zero_mul])
 have d:u=m*a:=by
  apply mul_right_cancel₀ j
  rw[g,e];ring
 have c:β=m*b:=e.trans (mul_comm _ _)
 refine⟨m,q m ⟨a,d⟩ ⟨b,c⟩,d,c,?_⟩
 intro D l o
 obtain⟨x,y,h⟩:=f
 have p:m=x*u+y*β:=by rw[d,c];linear_combination -m*h
 rw[p]
 exact dvd_add (dvd_mul_of_dvd_right l _) (dvd_mul_of_dvd_right o _)
end aU7
lemma l3i(l:q=1\/q=2){U:Finset K}(n:2600000000<=U.card)
  (u β:K->K[X])(h:∀z∈U,β z≠0)(o:∀z∈U,(u z).natDegree<=135264)
  (bd:∀z∈U,(β z).natDegree<=135264)
  (k:∀z∈U,∀e:K[X],e∣u z->e∣β z->e.natDegree<=64105)
  (det:∀ w:Fin 4->K,(∀i,w i∈U)->(Matrix.of fun i:Fin 4 =>
   ![u (w i),C ((w i)^q)*u (w i),β (w i),C ((w i)^q)*β (w i)]).det=0):
  ∃ V⊆U,2590000000<=V.card/\∃ a b c d:K[X],∃m:K->K[X],
   (∀z∈V,(m z).natDegree<=64105/\u z=m z*(a+C (z^q)*b)/\β z=m z*(c+C (z^q)*d)) /\
   ((b=0/\d=0)\/a*d+b*c≠0)/\(∀z∈V,∀D:K[X],D∣u z->D∣β z->D∣m z):=by
 obtain⟨a,b,c,d,ne,cap,e⟩:=aU7.lZI (q:=q) o bd det
 by_cases zero:a*d+b*c=0
 ·obtain⟨V,vu,size,A,D,cp,eq⟩:=aU7.project l n h ne zero e
  have j (z:K)(f:z∈V):=aU7.scalar cp (eq z f) (h z (vu f)) (k z (vu f))
  choose! m md ma mb mg using j
  refine⟨V,vu,size,A,0,D,0,m,?_,Or.inl ⟨rfl,rfl⟩,mg⟩
  intro z f
  simp only[mul_zero,add_zero]
  exact⟨md z f,ma z f,mb z f⟩
 have g:aU7.Tt q U u β (a*d+b*c).natDegree:=⟨a,b,c,d,zero,rfl,e⟩
 obtain⟨a0,b0,c0,d0,n0,dd,pr,ee⟩:=aU7.aij g
 obtain⟨V,vu,size,cp⟩:=aU7.eyl l U n0 pr
 have j (z:K)(f:z∈V):=
  aU7.scalar (cp z f) (ee z (vu f)) (h z (vu f)) (k z (vu f))
 choose! m md ma mb mg using j
 exact⟨V,vu,by omega,a0,b0,c0,d0,m,fun z f=>⟨md z f,ma z f,mb z f⟩,Or.inr n0,mg⟩
end TD
end
end ubr
end
section
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}{f:ubr S q}
noncomputable section
namespace TD
variable {s:f.TD}
namespace adR
variable (g:s.adR){r:f.abH}(p:age (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}(b:Batch g p i)
section
lemma cqK{J:Type*}(x:F)(P:J->K[X])(V:Finset J)(n:ℤ)
  (e:∀j∈V,GF i x (P j) n):GF i x (∑j∈V,P j) n:=by
 induction V using Finset.induction_on with
 | empty=>intro h;simp at h
 | @insert a V ha ih =>
  rw[Finset.sum_insert ha]
  exact(e a (Finset.mem_insert_self _ _)).add (ih fun j b=>e j (Finset.mem_insert_of_mem b))
lemma c5V(x:F)(R:Matrix (Fin 4) (Fin 4) K[X])(n t:ℤ)
  (e:∀j,GF i x (R j 0) n)(h:∀j,GF i x (R j 1) n)
  (u:∀j,GF i x (R j 2) t)(v:∀j,GF i x (R j 3) t):
  GF i x R.det (2*n+2*t):=by
 rw[Matrix.det_apply']
 apply cqK
 intro σ _
 rw[Fin.prod_univ_four]
 apply GF.weaken ((PY i x _).mul ((((e _).mul (h _)).mul (u _)).mul (v _)))
 omega
def mat(w:Fin 4->K)(a:K->K[X]):=
 Matrix.of fun j:Fin 4 =>
  ![a (w j),C ((w j)^q)*a (w j),b.β (w j),C ((w j)^q)*b.β (w j)]
lemma ua{z:K}(h:z∈b.W):b.u z=b.A z+b.k.m*b.β z:=by
 rw[b.ue h,b.ae h,b.βe h];rfl
lemma au{z:K}(h:z∈b.W):b.A z=b.u z+b.k.m*b.β z:=by
 rw[b.ua h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma amE(w:Fin 4->K)(d:∀j,w j∈b.W):
  (b.mat w b.u).det=(b.mat w b.A).det:=by
 let R:=b.mat w b.A
 let L:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 2
 have a:L.det=R.det:=Matrix.det_updateCol_add_smul_self R (by decide:(0:Fin 4)≠2) _
 have c:=Matrix.det_updateCol_add_smul_self L (by decide:(1:Fin 4)≠3) b.k.m
 refine Eq.trans ?_ (c.trans a)
 congr 1
 ext j k:1
 fin_cases k<;>simp[L,R,mat,Matrix.updateCol_apply,b.ua (d j),-map_pow]<;>ring
end
section
structure Pen (b:Batch g p i) where
 V:Finset K
 sub:V⊆b.W
 size:40100<=V.card
 qual:q=1\/q=2
 a0:K[X]
 a1:K[X]
 c0:K[X]
 c1:K[X]
 L:K->K[X]
 ld:∀z∈V,(L z).natDegree<=64105
 div71:∀z∈V,∀D:K[X],D∣b.u z->D∣b.β z->D∣L z
 common65:∀z∈V,∀w∈V,(L z).natDegree=(L w).natDegree
 ae:∀z∈V,b.A z=L z*(a0+C (z^q)*a1)
 ce:∀z∈V,b.β z=L z*(c0+C (z^q)*c1)
 kind:(a1=0/\c1=0)\/a0*c1+a1*c0≠0
 stable69:∀z∈V,∀w∈V,∀x:F,0<v4 i x jF->
  v4 i x (a0+C (z^q)*a1)=v4 i x (a0+C (w^q)*a1)
end
end Batch
namespace age
