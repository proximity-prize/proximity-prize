import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial ubi NQ lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK
open scoped Classical BigOperators
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
open jZ ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] jF
open ubQ.ub2.ugW (amh VH aum)
variable {U:Finset K}{P S:K->K[X]}{r t u g:K[X]}{ix Di:ℕ}
namespace ME
noncomputable section
variable (a:ME D U P S r t u g ix Di)
variable {M:Finset L}
namespace UM
variable {C:Finset I}(b:UM U D P S r t u g ix C)(w:atu M U D P S r t u g)
include w
omit w in
lemma k4h(j:K)(h:j∈U)(e:good D P S t j C<=1477262):
  4366590000000000-5000000000*(jR D:ℤ)<=gram (targets D) b.row j j:=by
 have k:=aGG D
 have g:=Finset.sum_le_sum (s:=regular D) fun i f=>(b.HO i f).2.2 j h
 have a:(∑i∈regular D,avJ D P S t j C i)<=good D P S t j C:=by
  rw[<-bsL]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have c:(∑i∈regular D,(avJ D P S t j C i:ℤ))<=1477262:=by
  exact_mod_cast a.trans e
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at g
 unfold gram targets
 rw[Finset.sum_image (ctT D).injOn,jR]
 change _<=∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i]
 omega
variable {s:ℤ}(ct:adH D)(ok:rate D r t u ix Di s C.card)
variable (fm:∀j∈U,1478981<=good D P S t j C+Di)
include a ct ok fm in
lemma jcg(c:2560<=Di)(cap:∀i,D.k i<=3)(g:∀i∈C,D.k i=0)(m:C.card<=D.n0)(j:K)(e:j∈U)(k:K)(f:k∈U)(p:j≠k):
  gram (b.GA M) (b.aIY (bhV D r t u ix C.card 8)) j k<=10000*(s*10000000000-7000000*(jR D:ℤ)) /\
  (s<=483->1477262< good D P S t j C->1477262< good D P S t k C ->
   gram (b.GA M) (b.aIY (bhV D r t u ix C.card 8)) j k <=-10000000000000000):=by
 have h:=b.bZz a w ct ok fm j e
 have l:=b.bZz a w ct ok fm k f
 have n:1478981<=good D P S t j C+Di:=fm j e
 have o:1478981<=good D P S t k C+Di:=fm k f
 have pair:=b.pair a w j e k f p
 unfold OZ width at h l
 unfold width at pair
 have d:=b.cRg a w ct cap g m j e k f 8 (by decide)
 rw[if_pos (show (8:ℤ)=8 from rfl)] at d
 rw[gs] at d
 clear*-d h l n o pair c
 split at d<;>omega
def eiq(D:kA)(c:ℕ)(s:ℤ)(B:ℕ):Prop:=
 ∃ (N:ℕ),(targets D).card<=N /\
 ∃ (l m e:ℤ)(h k p:ℝ),m<=765000/\s<=483/\2*l+(jR D:ℤ)<=873318 /\
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+c+s<=m+2*1478981+1048575 /\
  s*10000<=e+7*(jR D:ℤ) /\
  umd.level B l ((e:ℝ)/10000) m h k p N
include a b w
lemma l1Q(g:2560<=Di)(cap:∀i,D.k i<=3)(n:∀i∈C,D.k i=0)(z:C.card<=D.n0)(v:adH D)(s:ℤ)(B:ℕ)
  (O:eiq D (3*(r.natDegree+t.natDegree+ix)+2*Di) s B)
  (x:∀j∈U,1478981<=good D P S t j C+Di)
  (E:rate D r t u ix Di s C.card):
  U.card<=B+7651:=by
 obtain⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=O
 let V:=U.filter fun j=>good D P S t j C<=1477262
 let W:=U.filter fun j=>¬good D P S t j C<=1477262
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have G (j:K)(d:j∈U):gram (b.GA M) (b.aIY (bhV D r t u ix C.card 8)) j j<=m*100000000000000:=by
  have q:=b.bZz a w v E x j d
  have J:1478981<=good D P S t j C+Di:=x j d
  have A:=(b.right w j d).2
  have Q:=(a.base j d).2.1
  unfold OZ width at q
  unfold aLF cover at A
  have o:=b.cRg a w v cap n z j d j d 8 (by decide)
  rw[if_pos (show (8:ℤ)=8 from rfl)] at o
  rw[gs] at o
  clear*-o q J A Q tl g
  split at o<;>omega
 have f:=b.jcg a w v E x g cap n z
 have c:W.card<=7651:=by
  apply u3i.high W (b.GA M) (b.aIY (bhV D r t u ix C.card 8))
  ·intro i c
   exact le_trans (G i (Finset.mem_filter.mp c).1) (by clear*-ml;omega)
  intro i c j d y
  obtain⟨im,ip⟩:=Finset.mem_filter.mp c
  obtain⟨jm,q⟩:=Finset.mem_filter.mp d
  exact(f i im j jm y).2 sl (not_le.mp ip) (not_le.mp q)
 have R:V.card<=B:=by
  apply umd.scale V _ (b.aIY (bhV D r t u ix C.card 8)) _ (b.sub w) bound (l*100000000000000) (e*10000000000)
    (m*100000000000000) B (a:=h) (b:=k) (p:=p)
  ·push_cast
   rw[show (e:ℝ)*10000000000/100000000000000=(e:ℝ)/10000 by ring]
   simpa only[mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  ·intro i c
   rw[b.eBu a]
   have H:=b.k4h i (Finset.mem_filter.mp c).1 (Finset.mem_filter.mp c).2
   clear*-H dl
   omega
  ·exact fun i c=>G i (Finset.mem_filter.mp c).1
  intro i c j d y
  exact le_trans (f i (Finset.mem_filter.mp c).1 j (Finset.mem_filter.mp d).1 y).1 (by clear*-el;omega)
 omega
end UM
end
end ME
lemma lZa(h:adH D)(cap:∀i,D.k i<=3)
  (U:Finset K)(P:K->K[X])(j:Set.InjOn P U)(deg:∀y∈U,(P y).natDegree<=1048575)
  (c:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
  (Di:ℕ)(f:2560<=Di)(C:Finset I)(d:∀i∈C,D.k i=0)
  (b:∀y∈U,1478981<=((uff D (P y) 1 1)\C).card+Di)
  (s:ℤ)(B:ℕ)(o:ME.UM.eiq D (2*Di) s B)
  (n:ME.UM.rate D 1 1 1 0 Di s C.card)(l:C.card<=D.n0):
  U.card<=B+7651:=by
 have a:=ME.scalar j deg c (Di:=Di) (fun y m=>(b y m).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain⟨e⟩:=a.dG9 h cap (ME.fOP h) C d
 obtain⟨M,w⟩:=ME.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.l1Q a w f cap d l h s B (by simpa only[natDegree_one,zero_add,mul_zero] using o)
  (by simpa only[ME.UM.good,one_mul] using b) (by simpa only[natDegree_one] using n)
