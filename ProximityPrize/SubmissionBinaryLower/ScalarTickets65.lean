import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.LineH74
import ProximityPrize.SubmissionBinaryLower.LineH73
import ProximityPrize.SubmissionBinaryLower.LineH72
import ProximityPrize.SubmissionBinaryLower.LineH71
import ProximityPrize.SubmissionBinaryLower.LateTerminalMove71
import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.LineG68
import ProximityPrize.SubmissionBinaryLower.LineH70
import ProximityPrize.SubmissionBinaryLower.LineE68
import ProximityPrize.SubmissionBinaryLower.FourthABBill49
import ProximityPrize.SubmissionBinaryLower.FourthCollision48
import ProximityPrize.SubmissionBinaryLower.NoOverlap60
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearJet47
set_option Elab.async false
set_option linter.all false
section UnitFourthPrSelect48
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open unc uez ube uc3
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
def uASj {α β:Type} [DecidableEq β] (W:Finset α) (tag:α→β) (gap mass:α→ℕ) (l c:ℕ):Prop:=
  ∃cohortSet⊆W,90000010000<(cohortSet.image tag).card∧(∀y∈cohortSet,c≤gap y)∧(∀y∈cohortSet,mass y≤l+10)
theorem uBSz (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card)
  (wh:g.WF≤5613981)
  (side:uAYE x p B) (pa:udK.ueG S 84 f.a)
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (gap65:∀z∈W,udD.G_val g.WF g.k (Az z)<81301):
  let D:=(x.d u.z u.hz.mem).D
  D.n0+D.n1+D.n3≤105441∧D.n0+ucL D v.t≤12140 ∧ v.t.natDegree+excess v u.z≤10000 ∧
  uz2 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+excess v u.z)+2*(2241+D.n0+ucL D v.t)) ∧
  (∀ l c:ℕ,l≤D.n0 → 102875≤D.n0+D.n1+D.n3 →
   udI.Ledger.uij D (p.r u.z) v.t U (excess v u.z)
    (2241+l+ucL D v.t) c (uwJ D.n0 D.n1 D.n3)) ∧
  ucl.JoinedLedger68 D v.t (p.r u.z).natDegree U.natDegree (excess v u.z) (p.r u.z) U
   (fun l c=>c≤(p.r u.z).natDegree∧uASj W u.tag47 (fun y=>(udl.gap u y).natDegree) (udl.mass g Az) l c) false (udl.Pool71 u W (udl.mass g Az) (x.d u.z u.hz.mem).D.n0):=by
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< W.card)
 have a:=all y hy
 obtain ⟨s,t⟩:=side.1 u.z u.hz.mem
 obtain ⟨s',_,bt⟩:=side.2 y a.good
 have b:Agree w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have b':Agree w y s':=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have cop:IsCoprime (p.r u.z) (delta s'*p.r y*v.t):=by
  rw[←bt]
  exact (a.rb.mul_right a.sr.symm).mul_right ch.rt
 have tp:=u.pr_t x hq ch
 let d:=x.d u.z u.hz.mem
 have H:=uez.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
 have cp:=u.hz.cop
 rw[x.high u.z u.hz.mem] at cp
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
 have mir:=uez.uAVW u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
 obtain ⟨_,rfl,_,jG,_⟩:=uhr.uATe tp (x.chart u.z u.hz.mem)
 have du:=natDegree_le_of_dvd (u.u9C x ch a hu ur) u.hz.rn
 have dsp (f:Twin s):p.r u.z^12*U^7∣f.E*f.C0^2:=
  u.uCck b a.mem b' f (x.high u.z u.hz.mem) cop hu ur
 let qual:=uASj W u.tag47 (fun y=>(udl.gap u y).natDegree) (udl.mass g Az)
 have extra (l limit ℓ:ℕ) (hc53:qual l limit) (le:ℓ=min d.D.n0 (l+10)):
   uAHi s v.t (p.r u.z) U (excess v u.z) limit ℓ:=by
  obtain ⟨cohortSet,sub,many,cut,mass⟩:=hc53
  have cap:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact x.kcap u.z u.hz.mem i
  have lm (y:K) (hy:y∈cohortSet):udl.mass g Az y≤ℓ:=by
    rw[le]
    exact le_min ((udl.mass_low (g:=g) (y:=y) Az).trans (ucg.ueQ d cap).1.ge) (mass y hy)
  exact u.uBS4 x hq ch lm (fun i hi=>all i (sub hi)) many
    (le.trans_le (min_le_left _ _)) limit cut wh hu ur hc pa s tp un du cp dsp (fun y h=>gap65 y (sub h))
 -- One family of residue classes is enough for every label left by
 -- the first test. The short branch only needs the original cohort.
 have packetProof (l limit ℓ:ℕ) (hc53:qual l limit) (le:ℓ=min d.D.n0 (l+10))
   (c bonus:ℕ) (blocked:u8W s v.t (p.r u.z) U (excess v u.z) limit ℓ→False):
   uAWy s v.t (p.r u.z) U (excess v u.z) c d.D.n0 bonus (udl.Pool71 u W (udl.mass g Az) (x.d u.z u.hz.mem).D.n0 c bonus):=by
  intro f fc rd cheap lim gate fl
  have cap71:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact x.kcap u.z u.hz.mem i
  have bound71 (y:K):udl.mass g Az y≤d.D.n0:=
   (udl.mass_low (g:=g) (y:=y) Az).trans (ucg.ueQ d cap71).1.ge
  by_cases wz:uwL p=0
  ·obtain ⟨cohortSet,sub,many,cut,mass⟩:=hc53
   have lm (y:K) (hy:y∈cohortSet):udl.mass g Az y≤ℓ:=by
    rw[le]
    exact le_min (bound71 y) (mass y hy)
   exact False.elim (blocked (u.uBS6 x hq ch lm (fun i hi=>all i (sub hi)) many
    (le.trans_le (min_le_left _ _)) limit cut wh hu ur hc pa s tp un du cp dsp (fun y h=>gap65 y (sub h)) fl wz))
  intro T₇₁ sub many cut back
  exact u.uBS5 (W:=T₇₁) x hq ch (fun y _=>bound71 y) (fun i hi=>all i (sub hi)) many
    le_rfl c cut wh hu ur hc pa s tp un du cp dsp (fun y h=>gap65 y (sub h)) back fl wz f fc rd cheap lim gate
 obtain ⟨sm,led⟩:=uhr.uBTP t tp (p.r u.z) U (excess v u.z) du jG qual H extra (udl.Pool71 u W (udl.mass g Az) (x.d u.z u.hz.mem).D.n0) packetProof (by
  obtain ⟨f,fc,_⟩:=t
  exact uhr.uA95 f fc tp (u.jet50 x hq ch.rt) (x.chart u.z u.hz.mem)
   (u.uw8 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir) (by
  obtain ⟨f,fc,_⟩:=t
  exact uhr.uA94 f fc tp (u.jet50 x hq ch.rt) (x.chart u.z u.hz.mem)
   (u.uw8 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir)
 have jsmall:=ulf (x.d u.z u.hz.mem).D tp.tn
 have rsmall:=led.few
 obtain ⟨dt65,_⟩:=t.low65
 obtain ⟨f,fc,no75,_,sh,_⟩:=t
 have nd:=uhr.uA94 f fc tp (u.jet50 x hq ch.rt) (x.chart u.z u.hz.mem)
   (u.uw8 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir
 have eq:N47.H d.D=cost d.D+4194300:=by
  have z:=d.D.hWF_lo
  norm_num[wY] at z
  unfold N47.H cost wY
  omega
 let δ:=(denominator (d.D.gj 2)).natDegree
 let r:=(p.r u.z).natDegree
 let h:=v.t.natDegree
 let i:=excess v u.z
 let j:=ucL d.D v.t
 have nd65:12*(r:ℤ)+18*h+18*i+11*d.D.n3+5*j+2097166≤
   7*(cost d.D:ℤ)+8*((d.D.n0:ℤ)+d.D.n1):=by
  clear * - nd
  unfold r h i j d
  omega
 have js65:(j:ℤ)≤h:=by exact_mod_cast jsmall
 have dt':(δ:ℤ)≤cost d.D:=by exact_mod_cast dt65
 have ex75:1000000*(cost d.D:ℤ)+2460846*(d.D.n0:ℤ)+1230349*(d.D.n1:ℤ)-
   1146553*(d.D.n3:ℤ)-75293*(δ:ℤ)<295336000000:=by
  by_contra paid
  apply no75
  unfold ujH
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional d.D)
  have lo:=d.D.hWF_lo
  unfold cost at paid
  rw [show wY = 1048575 from rfl] at paid
  change 5242875 ≤ d.D.W_F+1 at lo
  unfold δ at paid
  clear * - ex lo paid
  unfold d at *
  omega
 have bound76:h+i≤10000:=by
  clear * - nd65 dt' ex75
  omega
 refine ⟨sm,by omega,bound76,?_,?_,led⟩
 ·change uz2 (N47.H d.D) d.D.n0 d.D.n1 d.D.n3 (3*(r+h+i)+2*(2241+d.D.n0+j))
  rw[eq]
  right
  have ok:=u9h.diag65 (cost d.D) d.D.n0 d.D.n1 d.D.n3 δ r h i j nd65 js65 dt' ex75
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  clear * - ok
  omega
 ·intro l c le hi
  have hs:=u9h.uDK1 (cost d.D) d.D.n0 d.D.n1 d.D.n3 δ r U.natDegree h i j c l
    (ubQ.back49 d.D (p.r u.z) v.t U) (udI.Ledger.tCut50 d.D v.t)
    nd65 (by exact_mod_cast du) js65 (by exact_mod_cast le) dt' ex75 (by exact_mod_cast hi)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have wt:(cost d.D:ℤ)=(d.D.W_F:ℤ)-5242874:=by
   have z:=d.D.hWF_lo
   unfold cost wY
   norm_num[wY] at z
   omega
  have eqS:(if (103000:ℤ)≤(d.D.n0:ℤ)+d.D.n1+d.D.n3 then (500:ℤ) else 503)=
    uwJ d.D.n0 d.D.n1 d.D.n3:=by
   unfold uwJ
   split_ifs <;> omega
  rw[wt,eqS] at hs
  unfold udI.Ledger.uij
  push_cast
  refine hs.trans (le_add_of_nonneg_right (mul_nonneg (by decide) ?_))
  unfold udI.Ledger.boost76
  split
  ·exact le_rfl
  exact le_max_left _ _
end LinearJet.Pencil.Reduced.Equiv
section
open uc3
open LinearJet.Pencil.Reduced.uez
open ube
open ucl
namespace LinearJet.Pencil
def uAYq:Prop:=
 ∀{D:ubN} {S:Finset K} {q:ℕ} {f:ubr S q} {j:f.LinearJet} {p:j.Pencil}
  {z y:K} {m:K[X]} {s:ubh D} {wR:f.Rich},
  Reduced.Equiv.Agree wR y s→unx s→p.Good y→p.Spec47 z m →
  p.d z y=0→IsCoprime (p.r y) (p.wj47 z m) →
  ∀{T₀ U V:K[X]},uh7 D T₀→IsCoprime (p.r y) T₀ →
  j.h y=U*V→IsCoprime (p.r y) V→U∣p.r y^98000 →U.natDegree≤(p.r y).natDegree →
  ∀ix:ℕ,uj3 D ix→upa D (p.r y) T₀ U ix
end LinearJet.Pencil
end
namespace LinearJet.Pencil.Reduced.Equiv
open unc uez ube
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
open uc3 uc3.udI uc3.udI.Ledger N47 ug2
open ugW (zcop zmap zapply)
local notation "L" => AlgebraicClosure K
variable {A R:K→ K[X]} {a b c i l:K} {n:ℕ} {o:L}
local notation "μ" => N47.ι
variable {M:Finset L} {Z₀:Finset I} {E H:Finset K} {G:K[X]} {ρ:K→ K}
section
theorem uAro {α:Type} (T:Finset α) (P:α→K→Prop)
 (h:∀i∈T,∀a b,P i a→P i b→a=b):
 ∃F:Finset K,F.card≤T.card∧∀a∉F,∀i∈T,¬P i a:=by
 let w (i:α):K:=if e:∃a,P i a then e.choose else 0
 refine ⟨T.image w,Finset.card_image_le,?_⟩
 intro a ha i hi p
 have e:∃a,P i a:=⟨a,p⟩
 exact ha (Finset.mem_image.mpr ⟨i,hi,h i hi _ _ (by simpa only [w,dif_pos e] using e.choose_spec) p⟩)
theorem uCWe {α:Type} (T:Finset α) (P:α→K→Prop) (n:ℕ)
 (h:∀i∈T,∃F:Finset K,F.card≤n∧∀a∉F,¬P i a):
 ∃F:Finset K,F.card≤T.card*n∧∀a∉F,∀i∈T,¬P i a:=by
 choose! F small ok using h
 refine ⟨T.biUnion F,Finset.card_biUnion_le.trans ?_,?_⟩
 ·exact (Finset.sum_le_sum small).trans (by rw[Finset.sum_const,smul_eq_mul])
 intro a ha i hi
 exact ok i hi a (fun h=>ha (Finset.mem_biUnion.mpr ⟨_,hi,h⟩))
def uzi (x:Pin f w g P Az) (i:I) (a:K):Prop:=
 v.t.eval (BinaryIRSProfile.domain i)≠0 ∧
 ∃c:K,upD.val (x.d u.z u.hz.mem).D i c∧u.u3o x i a c
theorem uDyp (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B):
 ∃F:Finset K,F.card≤(x.d u.z u.hz.mem).D.n0*5 ∧
  ∀a∉F,∀i∈(Finset.univ.filter fun i=>g.k i=0),¬u.uzi x i a:=by
 let d:=x.d u.z u.hz.mem
 unfold ubN.n0
 rw[d.orders]
 apply uCWe
 intro k hk
 have zero:d.D.k k=0:=by rw[d.orders];exact (Finset.mem_filter.mp hk).2
 obtain ⟨T,sz,ok⟩:=upD.few d k
 obtain ⟨F,sm,free⟩:=uAro T
  (fun c a=>v.t.eval (BinaryIRSProfile.domain k)≠0∧upD.val d.D k c∧u.u3o x k a c)
  (by
   rintro c _ a b ⟨tn,val,ea⟩ ⟨_,_,eb⟩
   by_contra ne
   have zn:(u.denom u.z).eval (BinaryIRSProfile.domain k)≠0:=by
    rw[denom,eval_mul];exact mul_ne_zero (usH ch.rn k) tn
   have ev:=u.uAl3 x hq k zn ea eb ne
   rw[ev] at val
   exact uD2O d k zero val)
 refine ⟨F,sm.trans sz,?_⟩
 rintro a ha ⟨tn,c,hc,ec⟩
 exact free a ha c (ok _ hc) ⟨tn,hc,ec⟩
theorem u4W (x:Pin f w g P Az) {s:ℕ}
 (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) Z₀)
 (real:u.umI A R a i) (hi:i∈H)
 {k:I} (hk:k∈Z₀) (hit:k∈Az a) (free:¬u.uzi x k a):
 (b.d (some (N47.x k))).ugd i=0:=by
 by_cases t:v.t.eval (BinaryIRSProfile.domain k)=0
 ·rw[b.dry _ t,uc7.ugd]
  have e:uc7.blank.pack60 i=∅:=by
   apply Finset.eq_empty_of_forall_notMem
   intro k hk
   exact (Finset.mem_filter.mp hk).2.1
  rw[e,Finset.sum_empty]
 apply uc7.zero_value
 by_contra! pos
 let Q:=R i*v.t
 let o:=BinaryIRSProfile.domain k
 have n:Q.eval o≠0:=by
  rw[show Q=R i*v.t from rfl,eval_mul]
  exact mul_ne_zero (usH (graph.base _ hi).2.2.1 k) t
 let c:=(A i).eval o/Q.eval o
 have fit:(A i).eval o=c*Q.eval o:=(div_mul_cancel₀ _ n).symm
 have fibre:=uCC1 _ k _ _ _ n fit (graph.graph i hi).1 (pos.trans_le (b.low k hk i hi))
 apply free
 refine ⟨t,c,fibre,?_⟩
 obtain ⟨ha,d,na,ra⟩:=real
 have e:(u.numer a).eval o=c*(u.denom a).eval o:=by
  rw[na,denom,ra,mul_assoc,eval_mul,fit]
  change _=c*(d*Q).eval o
  simp only[Q,eval_mul]
  ring
 rw[numer,eval_add,eval_mul,u.uuh x ha k hit] at e
 change (u.denom u.z).eval o*(u₀ k+a^q*u₁ k)+(v.u u.z a).eval o=c*(u.denom a).eval o at e
 unfold u3o
 change (u.denom a).eval o*c+(v.u u.z a).eval o=(u₀ k+a^q*u₁ k)*(u.denom u.z).eval o
 rw[mul_comm _ c,←e,add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
end
section
def u5T (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575):
 Motion L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+excess v u.z):=by
  rw[bw]
  unfold excess wY
  omega
 exact ⟨p.r₀.map μ,p.r₁.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   2790,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+excess v u.z,
   natDegree_map_le.trans (udl.valence u hq).1,natDegree_map_le.trans (udl.valence u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem u8q (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Admit B g a):
 let N:=u.u5T hq box bw
 let G:=(udl.gap u a).map μ
 G∣N.cut (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v ∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.gap u a∣u.numer a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.r₁:=p.cop.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[Pencil.r,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.numer a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[numer,Reduced.u,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
def uBF5 (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575):
 Motion L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+excess v u.z):=by
  rw[bw]
  unfold excess wY
  omega
 exact ⟨p.r₀.map μ,p.r₁.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   1200,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+excess v u.z,
   natDegree_map_le.trans (udl.valence u hq).1,natDegree_map_le.trans (udl.valence u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem uDLd (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Admit B g a):
 let N:=u.uBF5 hq box bw
 let G:=(udl.gap u a).map μ
 G∣N.cut (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v ∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.gap u a∣u.numer a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.r₁:=p.cop.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[Pencil.r,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.numer a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[numer,Reduced.u,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
def uBF576S (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575):
 Motion L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+excess v u.z):=by
  rw[bw]
  unfold excess wY
  omega
 exact ⟨p.r₀.map μ,p.r₁.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   2000,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+excess v u.z,
   natDegree_map_le.trans (udl.valence u hq).1,natDegree_map_le.trans (udl.valence u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem uDLd76S (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Admit B g a):
 let N:=u.uBF576S hq box bw
 let G:=(udl.gap u a).map μ
 G∣N.cut (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v ∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.gap u a∣u.numer a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.r₁:=p.cop.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[Pencil.r,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.numer a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[numer,Reduced.u,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
def uBF576T (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575):
 Motion L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+excess v u.z):=by
  rw[bw]
  unfold excess wY
  omega
 exact ⟨p.r₀.map μ,p.r₁.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   320,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+excess v u.z,
   natDegree_map_le.trans (udl.valence u hq).1,natDegree_map_le.trans (udl.valence u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem uDLd76T (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Admit B g a):
 let N:=u.uBF576T hq box bw
 let G:=(udl.gap u a).map μ
 G∣N.cut (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v ∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.gap u a∣u.numer a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.r₁:=p.cop.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[Pencil.r,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.numer a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[numer,Reduced.u,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
def uBF576V (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575):
 Motion L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+excess v u.z):=by
  rw[bw]
  unfold excess wY
  omega
 exact ⟨p.r₀.map μ,p.r₁.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   240,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+excess v u.z,
   natDegree_map_le.trans (udl.valence u hq).1,natDegree_map_le.trans (udl.valence u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem uDLd76V (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Admit B g a):
 let N:=u.uBF576V hq box bw
 let G:=(udl.gap u a).map μ
 G∣N.cut (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v ∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.gap u a∣u.numer a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.r₁:=p.cop.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[Pencil.r,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.numer a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[numer,Reduced.u,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
def uBF576W (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575):
 Motion L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+excess v u.z):=by
  rw[bw]
  unfold excess wY
  omega
 exact ⟨p.r₀.map μ,p.r₁.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   2000,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+excess v u.z,
   natDegree_map_le.trans (udl.valence u hq).1,natDegree_map_le.trans (udl.valence u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem uDLd76W (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Admit B g a):
 let N:=u.uBF576W hq box bw
 let G:=(udl.gap u a).map μ
 G∣N.cut (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v ∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.gap u a∣u.numer a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.r₁:=p.cop.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[Pencil.r,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.numer a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[numer,Reduced.u,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
theorem u5F (a:K) (x:L) (ok:zmap x (p.r a)≠0):
 IsCoprime (X-C x) ((udl.gap u a).map μ):=by
 have h:IsCoprime (X-C x) ((p.r a).map μ):=
   (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (fun h=>ok (dvd_iff_isRoot.mp h))
 exact h.of_isCoprime_of_dvd_right (Polynomial.map_dvd μ (EuclideanDomain.gcd_dvd_left _ _))
theorem uDAc (p:j.Pencil) (hq:q=1∨q=2) (M:Finset L):
 ∃F:Finset K,F.card≤M.card∧∀a∉F,∀o∈M,zmap o (p.r a)≠0:=by
 apply uAro M (fun o a=>zmap o (p.r a)=0)
 intro o _ a b ha hb
 by_contra ne
 exact (((zcop _ _).mp (p.pair_r hq ne) o).resolve_left (not_not.mpr ha)) hb
theorem u5X (x:Pin f w g P Az) (hq:q=1∨q=2) (ad:u.Admit B g a)
 (sz:6≤W.card) (i:I) (hi:i∈J60 (x.d u.z u.hz.mem).D v.t):i∈Az a:=by
 have h:=(Finset.mem_filter.mp hi).2
 rw[(x.d u.z u.hz.mem).orders] at h
 have t:i∈udl.sites g (normalize v.t):=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,?_⟩
  change (normalize v.t).IsRoot _
  rw[←Polynomial.dvd_iff_isRoot,dvd_normalize_iff,Polynomial.dvd_iff_isRoot]
  exact h.2
 exact (udl.at_sites (x.d a ad.good.mem) (udl.charges u x hq ad.mem ad.st) i t W sz).1
end
section
theorem uDhj {j:K} (ha:a∈u.V) (hi:i∈u.V)
 (tag:u.tag47 a=u.tag47 i) (cop:IsCoprime (A j) (R j))
 (pr:∃d:K[X],u.numer i=d*A j∧p.r i=d*R j):u.umI A R a j:=by
 obtain ⟨d,na,ra⟩:=pr
 have nd:d*R j≠0:=ra ▸ (u.good i hi).rn
 have dn:=left_ne_zero_of_mul nd
 have rn:=right_ne_zero_of_mul nd
 have e:=(u.tags ha hi).mp tag
 rw[denom,denom,ra,na] at e
 have z:u.numer a*R j=A j*p.r a:=by
  apply mul_left_cancel₀ (mul_ne_zero dn v.tn)
  linear_combination e
 have dvd:R j∣p.r a:=cop.symm.dvd_of_dvd_mul_left (by rw[←z];exact dvd_mul_left _ _)
 obtain ⟨r,hr⟩:=dvd
 refine ⟨ha,r,?_,hr.trans (mul_comm _ _)⟩
 apply mul_right_cancel₀ rn
 rw[z,hr]
 ring
theorem u3m (e:u.umI A R a i):
 (udl.gap u a).natDegree≤(p.r u.z).natDegree ∧
 (p.r u.z).natDegree≤(udl.gap u a).natDegree+(R i).natDegree:=by
 obtain ⟨ha,d,na,ra⟩:=e
 have n:=(u.good _ ha).rn
 have m:d*R i≠0:=ra ▸ n
 have gc:udl.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have dn:udl.gap u a≠0:=by rintro h;rw[h,zero_dvd_iff] at gc;exact n gc
 have dvd:d∣udl.gap u a:=EuclideanDomain.dvd_gcd ⟨_,ra⟩ ⟨_,na⟩
 rw[u.same a ha]
 refine ⟨natDegree_le_of_dvd gc n,?_⟩
 rw[ra,natDegree_mul (left_ne_zero_of_mul m) (right_ne_zero_of_mul m)]
 exact Nat.add_le_add_right (natDegree_le_of_dvd dvd dn) _
theorem u4O (D:ubN) (ad:u.Admit B g a) (e:u.umI A R a i):
 uff D (u.numer a) (u.denom a) v.t⊆uff D (A i) (R i*v.t) v.t:=by
 obtain ⟨_,d,na,ra⟩:=e
 intro k hk
 obtain ⟨m,w,h⟩:=Finset.mem_filter.mp hk
 have n:=usH (ad.sn.of_isCoprime_of_dvd_left (show d∣p.r a from ⟨_,ra⟩)) k
 refine Finset.mem_filter.mpr ⟨m,w,?_⟩
 rw[denom,na,ra,mul_assoc,eval_mul,eval_mul] at h
 apply mul_left_cancel₀ n
 rw[h]
 ring
def ucJ (g:Model u₀ u₁ q):=Finset.univ.filter fun i=>g.k i=0
theorem umG {a:K} {P:K[X]} {A:Finset I} (d:NativeAt g a P A):
 (ucJ g).card=d.D.n0:=by unfold ubN.n0;rw[d.orders];rfl
theorem uA2o (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountB68 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.Bill u x U (excess v u.z) a):
 b.Room60 M∧5*(b.box60 M).W<b.reward M i+5*(11150*udl.mass g Az a+
  20000*ucL (x.d u.z u.hz.mem).D v.t+2790*(udl.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.uAk5 ground graph (x.chart u.z u.hz.mem) pay (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2q (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountG68 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.Bill u x U (excess v u.z) a):
 b.uARG M∧5*(b.boxG68 M).W<b.u8b M i+5*(10000*udl.mass g Az a+
  20000*ucL (x.d u.z u.hz.mem).D v.t+2790*(udl.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.uDGa ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2r (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH70 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.Bill u x U (excess v u.z) a):
 b.uARH M∧5*(b.boxH70 M).W<b.u8c M i+5*(9150*udl.mass g Az a+
  20000*ucL (x.d u.z u.hz.mem).D v.t+2790*(udl.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.uDGb ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2s (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH71 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.Bill u x U (excess v u.z) a):
 b.uARI M∧5*(b.boxH71 M).W<b.u8d M i+5*(8334*udl.mass g Az a+
  20000*ucL (x.d u.z u.hz.mem).D v.t+2790*(udl.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.uDGc ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH74 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.Bill u x U (excess v u.z) a):
 b.uARL M∧5*(b.boxH74 M).W<b.u8g M i+5*(10100*udl.mass g Az a+
  20000*ucL (x.d u.z u.hz.mem).D v.t+1200*(udl.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.uDGf ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v76S (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH7476S (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.Bill u x U (excess v u.z) a):
 b.uARL76S M∧5*(b.boxH7476S M).W<b.u8g76S M i+5*(10150*udl.mass g Az a+
  20000*ucL (x.d u.z u.hz.mem).D v.t+2000*(udl.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.uDGf76S ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v76T (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH7476T (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.Bill u x U (excess v u.z) a):
 b.uARL76T M∧5*(b.boxH7476T M).W<b.u8g76T M i+5*(12134*udl.mass g Az a+
  20000*ucL (x.d u.z u.hz.mem).D v.t+320*(udl.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.uDGf76T ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v76V (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH7476V (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.Bill u x U (excess v u.z) a):
 b.uARL76V M∧5*(b.boxH7476V M).W<b.u8g76V M i+5*(11338*udl.mass g Az a+
  20000*ucL (x.d u.z u.hz.mem).D v.t+240*(udl.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.uDGf76V ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2v76W (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH7476W (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.Bill u x U (excess v u.z) a):
 b.uARL76W M∧5*(b.boxH7476W M).W<b.u8g76W M i+5*(10500*udl.mass g Az a+
  20000*ucL (x.d u.z u.hz.mem).D v.t+2000*(udl.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.uDGf76W ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2u (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH73 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.Bill u x U (excess v u.z) a):
 b.uARK M∧5*(b.boxH73 M).W<b.u8f M i+5*(8480*udl.mass g Az a+
  20000*ucL (x.d u.z u.hz.mem).D v.t+2790*(udl.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.uDGe ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2t (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH72 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.Bill u x U (excess v u.z) a):
 b.uARJ M∧5*(b.boxH72 M).W<b.u8e M i+5*(10328*udl.mass g Az a+
  20000*ucL (x.d u.z u.hz.mem).D v.t+2790*(udl.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.uDGd ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem uA2p (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountE68 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.Bill u x U (excess v u.z) a):
 b.uARF M∧5*(b.boxE68 M).W<b.reward M i+5*(10000*udl.mass g Az a+
  20000*ucL (x.d u.z u.hz.mem).D v.t+2790*(udl.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.uDGZ ground graph (x.chart u.z u.hz.mem) pay (umG d) hi _ _ ?_ kg deg ?_ no
 ·rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.uxw x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.u4O _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
end
section
theorem uDK3 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (big:5000000000000000≤W.card)
 (pa:udK.ueG S 84 f.a) (bad:∀z∈S,ubx.ufs u₀ u₁ (Az z))
 (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
 (pay:upa (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z)):
 ∃E⊆W,W.card≤E.card+3007177325∧∃(H:Finset K) (A R:K→ K[X]) (G:K[X]) (ρ:K→ K),
 udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) (2241+2097152) ∧
 ∀a∈E,ρ a∈H∧u.umI A R a (ρ a):=by
 have pick (t:RatK) (h:t∈W.image u.tag47):∃y∈W,u.tag47 y=t:=Finset.mem_image.mp h
 choose! rep sr er using pick
 let ρ:=fun a=>rep (u.tag47 a)
 let J:=W.image ρ
 have eq (a:K) (ha:a∈W):u.tag47 (ρ a)=u.tag47 a:=er _ (Finset.mem_image_of_mem _ ha)
 have sub:J⊆W:=by
  intro b hb
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
  exact sr _ (Finset.mem_image_of_mem _ ha)
 have inj:Set.InjOn u.tag47 J:=by
  intro b hb c hc h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hc
  rw[eq _ ha,eq _ hm] at h
  exact congrArg rep h
 have sz:6≤J.card:=by
  by_contra! small
  have se:W.image u.tag47⊆J.image u.tag47:=by
   intro t ht
   obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
   exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem ρ ha,eq _ ha⟩
  have k:=u.pool60 (N:=5) x hq bad ch all
    ((Finset.card_le_card se).trans (Finset.card_image_le.trans (by omega)))
  omega
 have d:=u.pr_data x hq ch (W:=J) (fun y hy=>all _ (sub hy)) sz inj hu ur hc
   (loss:=2241+2097152) (by
    intro y hy
    have h:=Finset.card_le_univ (u.lost x y)
    rw[BinaryIRSProfile.card_index] at h
    omega)
 obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
 have tp:=u.pr_t x hq ch
 obtain ⟨H,sH,hH,A,R,G,graph,expr,_⟩:=uBAG (x.chart u.z u.hz.mem) tp
   (fun n=>uhr.uAmf σ n (u.jet50 x hq ch.rt) tp (x.chart u.z u.hz.mem)
     (u.uw8 x hq ch.rt pa tp)) d (fun _ _ _ _ ne=>u.pr_cop hq ch ne)
 let E:=W.filter fun a=>ρ a∈H
 have sE:E⊆W:=Finset.filter_subset _ _
 have miss:(W\E).image u.tag47⊆(J\H).image u.tag47:=by
  intro t ht
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
  obtain ⟨m,n⟩:=Finset.mem_sdiff.mp ha
  exact Finset.mem_image.mpr ⟨ρ a,Finset.mem_sdiff.mpr
    ⟨Finset.mem_image_of_mem ρ m,fun h=>n (Finset.mem_filter.mpr ⟨m,h⟩)⟩,eq _ m⟩
 have cap:((W\E).image u.tag47).card ≤28520:=by
  apply (Finset.card_le_card miss).trans
  apply Finset.card_image_le.trans
  rw[Finset.card_sdiff_of_subset sH]
  have:=pay.bounds.1
  omega
 have few:=u.pool60 x hq bad ch (fun _ h=>all _ (Finset.mem_sdiff.mp h).1) cap
 rw[Finset.card_sdiff_of_subset sE] at few
 refine ⟨E,sE,by omega,H,A,R,G,ρ,graph,?_⟩
 intro a ha
 obtain ⟨ma,h⟩:=Finset.mem_filter.mp ha
 exact ⟨h,u.uDhj (all _ ma).mem (all _ (sub (sH h))).mem
   (eq a ma).symm (graph.cop _ h) (expr _ h)⟩
end
section
theorem uBdt (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountB68 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.Room60 M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.u5D x hq ch all sz b real avoid
 let N:=u.u5T hq (b.box60 M) rfl
 let p₀:=b.usy f₁ f₂ u₀ u₁ M
 have enough:ug2.billT (b.box60 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.box60 M).w)<Fintype.card (Col (b.box60 M)):=
   b.utq ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.box60 M).T<Fintype.card K:=by
  change q*362279250<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.box60 M)→ L) (ok:Meets p₀ c) (tests:ug2.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply u14
   apply u.uuh x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.u5X x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.u8q hq (b.box60 M) rfl ad
  refine b.uDhI ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((udl.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.u5F a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.uA2o x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=ug2.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.pay60 hq room (ucJ g) (umG d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.uCOa f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.uCOi ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.uCO6 f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 14100≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.uCOy ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.uCOq ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 14100≤20000 by decide).trans hj
theorem uBdv (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountG68 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARG M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.u5D x hq ch all sz b real avoid
 let N:=u.u5T hq (b.boxG68 M) rfl
 let p₀:=b.us0 f₁ f₂ u₀ u₁ M
 have enough:ug2.billT (b.boxG68 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxG68 M).w)<Fintype.card (Col (b.boxG68 M)):=
   b.uC9E ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxG68 M).T<Fintype.card K:=by
  change q*364799000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxG68 M)→ L) (ok:Meets p₀ c) (tests:ug2.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply u14
   apply u.uuh x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.u5X x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.u8q hq (b.boxG68 M) rfl ad
  refine b.uDhK ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((udl.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.u5F a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.uA2q x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=ug2.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payG68 hq room (ucJ g) (umG d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.uCOc f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.uCOk ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.uCO8 f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 12950≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.uCO0 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.uCOs ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 12950≤18850 by decide).trans hj
theorem uBdw (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH70 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARH M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.u5D x hq ch all sz b real avoid
 let N:=u.u5T hq (b.boxH70 M) rfl
 let p₀:=b.us1 f₁ f₂ u₀ u₁ M
 have enough:ug2.billT (b.boxH70 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH70 M).w)<Fintype.card (Col (b.boxH70 M)):=
   b.uC9F ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH70 M).T<Fintype.card K:=by
  change q*339828630<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH70 M)→ L) (ok:Meets p₀ c) (tests:ug2.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply u14
   apply u.uuh x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.u5X x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.u8q hq (b.boxH70 M) rfl ad
  refine b.uDhL ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((udl.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.u5F a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.uA2r x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=ug2.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH70 hq room (ucJ g) (umG d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.uCOd f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.uCOl ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.uCO9 f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 12100≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.uCO1 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.uCOt ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 12100≤18000 by decide).trans hj
theorem uBdx (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH71 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARI M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.u5D x hq ch all sz b real avoid
 let N:=u.u5T hq (b.boxH71 M) rfl
 let p₀:=b.us2 f₁ f₂ u₀ u₁ M
 have enough:ug2.billT (b.boxH71 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH71 M).w)<Fintype.card (Col (b.boxH71 M)):=
   b.uC9G ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH71 M).T<Fintype.card K:=by
  change q*340000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH71 M)→ L) (ok:Meets p₀ c) (tests:ug2.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply u14
   apply u.uuh x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.u5X x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.u8q hq (b.boxH71 M) rfl ad
  refine b.uDhM ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((udl.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.u5F a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.uA2s x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=ug2.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH71 hq room (ucJ g) (umG d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.uCOe f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.uCOm ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.uCPA f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 11284≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.uCO2 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.uCOu ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 11284≤17184 by decide).trans hj
theorem uBd0 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH74 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.u5D x hq ch all sz b real avoid
 let N:=u.uBF5 hq (b.boxH74 M) rfl
 let p₀:=b.us5 f₁ f₂ u₀ u₁ M
 have enough:ug2.billT (b.boxH74 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH74 M).w)<Fintype.card (Col (b.boxH74 M)):=
   b.uC9J ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH74 M).T<Fintype.card K:=by
  change q*380000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH74 M)→ L) (ok:Meets p₀ c) (tests:ug2.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply u14
   apply u.uuh x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.u5X x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.uDLd hq (b.boxH74 M) rfl ad
  refine b.uDhP ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((udl.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.u5F a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.uA2v x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=ug2.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH74 hq room (ucJ g) (umG d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.uCOh f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.uCOp ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.uCPD f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 11608≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.uCO5 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.uCOx ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 11608≤17508 by decide).trans hj
theorem uBd076S (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH7476S (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL76S M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.u5D x hq ch all sz b real avoid
 let N:=u.uBF576S hq (b.boxH7476S M) rfl
 let p₀:=b.us576S f₁ f₂ u₀ u₁ M
 have enough:ug2.billT (b.boxH7476S M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH7476S M).w)<Fintype.card (Col (b.boxH7476S M)):=
   b.uC9J76S ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7476S M).T<Fintype.card K:=by
  change q*339828630<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7476S M)→ L) (ok:Meets p₀ c) (tests:ug2.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply u14
   apply u.uuh x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.u5X x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.uDLd76S hq (b.boxH7476S M) rfl ad
  refine b.uDhP76S ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((udl.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.u5F a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.uA2v76S x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=ug2.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH7476S hq room (ucJ g) (umG d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.uCOh76S f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.uCOp76S ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.uCPD76S f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 12100≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.uCO576S ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.uCOx76S ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 12100≤18000 by decide).trans hj
theorem uBd076T (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH7476T (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL76T M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.u5D x hq ch all sz b real avoid
 let N:=u.uBF576T hq (b.boxH7476T M) rfl
 let p₀:=b.us576T f₁ f₂ u₀ u₁ M
 have enough:ug2.billT (b.boxH7476T M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH7476T M).w)<Fintype.card (Col (b.boxH7476T M)):=
   b.uC9J76T ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7476T M).T<Fintype.card K:=by
  change q*364799000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7476T M)→ L) (ok:Meets p₀ c) (tests:ug2.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply u14
   apply u.uuh x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.u5X x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.uDLd76T hq (b.boxH7476T M) rfl ad
  refine b.uDhP76T ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((udl.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.u5F a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.uA2v76T x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=ug2.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH7476T hq room (ucJ g) (umG d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.uCOh76T f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.uCOp76T ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.uCPD76T f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 12950≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.uCO576T ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.uCOx76T ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 12950≤18850 by decide).trans hj
theorem uBd076V (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH7476V (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL76V M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.u5D x hq ch all sz b real avoid
 let N:=u.uBF576V hq (b.boxH7476V M) rfl
 let p₀:=b.us576V f₁ f₂ u₀ u₁ M
 have enough:ug2.billT (b.boxH7476V M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH7476V M).w)<Fintype.card (Col (b.boxH7476V M)):=
   b.uC9J76V ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7476V M).T<Fintype.card K:=by
  change q*339828630<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7476V M)→ L) (ok:Meets p₀ c) (tests:ug2.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply u14
   apply u.uuh x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.u5X x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.uDLd76V hq (b.boxH7476V M) rfl ad
  refine b.uDhP76V ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((udl.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.u5F a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.uA2v76V x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=ug2.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH7476V hq room (ucJ g) (umG d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.uCOh76V f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.uCOp76V ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.uCPD76V f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 12100≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.uCO576V ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.uCOx76V ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 12100≤18000 by decide).trans hj
theorem uBd076W (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH7476W (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARL76W M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.u5D x hq ch all sz b real avoid
 let N:=u.uBF576W hq (b.boxH7476W M) rfl
 let p₀:=b.us576W f₁ f₂ u₀ u₁ M
 have enough:ug2.billT (b.boxH7476W M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH7476W M).w)<Fintype.card (Col (b.boxH7476W M)):=
   b.uC9J76W ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH7476W M).T<Fintype.card K:=by
  change q*364799000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH7476W M)→ L) (ok:Meets p₀ c) (tests:ug2.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply u14
   apply u.uuh x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.u5X x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.uDLd76W hq (b.boxH7476W M) rfl ad
  refine b.uDhP76W ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((udl.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.u5F a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.uA2v76W x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=ug2.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH7476W hq room (ucJ g) (umG d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.uCOh76W f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.uCOp76W ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.uCPD76W f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 12450≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.uCO576W ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.uCOx76W ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 12450≤18350 by decide).trans hj
theorem uBdz (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH73 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARK M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.u5D x hq ch all sz b real avoid
 let N:=u.u5T hq (b.boxH73 M) rfl
 let p₀:=b.us4 f₁ f₂ u₀ u₁ M
 have enough:ug2.billT (b.boxH73 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH73 M).w)<Fintype.card (Col (b.boxH73 M)):=
   b.uC9I ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH73 M).T<Fintype.card K:=by
  change q*381586166<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH73 M)→ L) (ok:Meets p₀ c) (tests:ug2.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply u14
   apply u.uuh x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.u5X x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.u8q hq (b.boxH73 M) rfl ad
  refine b.uDhO ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((udl.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.u5F a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.uA2u x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=ug2.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH73 hq room (ucJ g) (umG d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.uCOg f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.uCOo ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.uCPC f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 11430≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.uCO4 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.uCOw ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 11430≤17330 by decide).trans hj
theorem uBdy (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH72 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARJ M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.u5D x hq ch all sz b real avoid
 let N:=u.u5T hq (b.boxH72 M) rfl
 let p₀:=b.us3 f₁ f₂ u₀ u₁ M
 have enough:ug2.billT (b.boxH72 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH72 M).w)<Fintype.card (Col (b.boxH72 M)):=
   b.uC9H ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxH72 M).T<Fintype.card K:=by
  change q*340000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH72 M)→ L) (ok:Meets p₀ c) (tests:ug2.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply u14
   apply u.uuh x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.u5X x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.u8q hq (b.boxH72 M) rfl ad
  refine b.uDhN ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((udl.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.u5F a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.uA2t x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=ug2.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH72 hq room (ucJ g) (umG d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.uCOf f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.uCOn ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.uCPB f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 13278≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.uCO3 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.uCOv ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 13278≤19178 by decide).trans hj
theorem uBdu (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountE68 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (ucJ g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (room:b.uARF M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.u5D x hq ch all sz b real avoid
 let N:=u.u5T hq (b.boxE68 M) rfl
 let p₀:=b.usz f₁ f₂ u₀ u₁ M
 have enough:ug2.billT (b.boxE68 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxE68 M).w)<Fintype.card (Col (b.boxE68 M)):=
   b.uC9C ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (umG d) room
 have size:q*(b.boxE68 M).T<Fintype.card K:=by
  dsimp only[boxE68,ug2.u6h]
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxE68 M)→ L) (ok:Meets p₀ c) (tests:ug2.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply u14
   apply u.uuh x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.u5X x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.u8q hq (b.boxE68 M) rfl ad
  refine b.uDhJ ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((udl.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.u5F a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.uA2p x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=ug2.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payE68 hq room (ucJ g) (umG d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.uCOb f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.uCOj ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.uCO7 f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 14100≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.uCOz ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.uCOr ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 14100≤20000 by decide).trans hj
end
section
theorem uBlk (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y)
 (pa:udK.ueG S 84 f.a) (bad:∀z∈S,ubx.ufs u₀ u₁ (Az z))
 (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
 (pay:upa (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 (no:∀a∈W,¬udl.Bill u x U (excess v u.z) a):
 ∃E⊆W,W.card≤E.card+5000000000000000∧FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 by_cases big:5000000000000000≤W.card
 case neg=>exact ⟨W,Finset.Subset.refl _,by omega,uwE (by omega)⟩
 have sz:6≤W.card:=by omega
 obtain ⟨T,sub,szT,H,A,R,G,ρ,graph,real⟩:=u.uDK3 x hq ch all big pa bad hu ur hc pay
 let d:=x.d u.z u.hz.mem
 have ct:=x.chart u.z u.hz.mem
 obtain ⟨ha,hb⟩:=u.pr_ha x ch
 have lim:=pay.bounds.1
 have few:=pay.bounds.2
 obtain ⟨b⟩:=graph.ledger ct (x.kcap u.z u.hz.mem)
   (udI.uAhO ct (by omega) ha hb) (ucJ g)
   (by intro i hi;rw[d.orders];exact (Finset.mem_filter.mp hi).2)
 obtain ⟨M,ground⟩:=udI.ground (D:=d.D) (U:=H) (P:=A) (S:=R)
  (r:=p.r u.z) (t:=v.t) (u:=U) (g:=G)
 obtain ⟨a,h⟩:=Finset.card_pos.mp (show 0<T.card by omega)
 have ready:(b.uks M).card≤200000000 ∧ ∀E:Finset K,E⊆T →
    (∀a∈E,∀o∈b.uks M,zmap o (p.r a)≠0) →
    (∀a∈E,∀i∈ucJ g,¬u.uzi x i a) → 1000000000≤E.card →
    FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
  rcases pay.uDdK graph.tn (ugW.uBVz ct (u.pr_t x hq ch)) with ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac
  ·have room:=(u.uA2o x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.uBS8 M room,fun E sE avoid clear bigE=>
     u.uBdt x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.uA2q x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.uBTA M room,fun E sE avoid clear bigE=>
     u.uBdv x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.uA2p x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.uBS9 M room,fun E sE avoid clear bigE=>
     u.uBdu x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.uA2r x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.uBTB M room,fun E sE avoid clear bigE=>
     u.uBdw x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.uA2s x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.uBTC M room,fun E sE avoid clear bigE=>
     u.uBdx x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.uA2t x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.uBTD M room,fun E sE avoid clear bigE=>
     u.uBdy x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.uA2u x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.uBTE M room,fun E sE avoid clear bigE=>
     u.uBdz x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.uA2v x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.uBTF M room,fun E sE avoid clear bigE=>
     u.uBd0 x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.uA2v76S x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.uBTF76S M room,fun E sE avoid clear bigE=>
     u.uBd076S x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.uA2v76T x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.uBTF76T M room,fun E sE avoid clear bigE=>
     u.uBd076T x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.uA2v76V x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.uBTF76V M room,fun E sE avoid clear bigE=>
     u.uBd076V x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.uA2v76W x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.uBTF76W M room,fun E sE avoid clear bigE=>
     u.uBd076W x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
 obtain ⟨small,finish⟩:=ready
 obtain ⟨F,hF,free⟩:=u.uDyp x hq ch
 obtain ⟨J,hJ,clear⟩:=uDAc p hq (b.uks M)
 let E:=T\(F∪J)
 have lost:T.card≤E.card+(F∪J).card:=by
  have:=Finset.card_le_card (show T⊆E∪(F∪J) by
   intro a ha
   by_cases h:a∈F∪J
   ·exact Finset.mem_union_right _ h
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,h⟩))
  exact this.trans (Finset.card_union_le _ _)
 have both:=Finset.card_union_le F J
 have sE:E⊆T:=Finset.sdiff_subset
 refine ⟨E,sE.trans sub,by omega,?_⟩
 refine finish E sE ?_ ?_ (by omega)
 ·intro a ha
  exact clear a (fun h=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ h))
 intro a ha
 exact free a (fun h=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ h))
end
end LinearJet.Pencil.Reduced.Equiv
namespace LinearJet.Pencil.Reduced.Equiv
open unc uez ube uc3
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
theorem uCHs {y:K} (hy:y∈u.V):
  (udl.gap u y).natDegree≤(p.r u.z).natDegree:=by
 rw[u.same y hy]
 exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) (u.good _ hy).rn
theorem uCn3 (price:uADM) (finance:LinearJet.Pencil.uAYq)
  (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g) (ch:Chosen u g B)
  (gap52:∀z∈W,udD.G_val g.WF g.k (Az z)<81301)
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (side:SideG x p B)
  (pa:udK.ueG S 84 f.a) (bad:∀z∈S,ubx.ufs u₀ u₁ (Az z)):
  ∃E⊆W,FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q) ∧
   ∃A⊆W\E,W.card≤ A.card+E.card+1335000000000000000 ∧
    (A.image u.tag47).card≤90000010000:=by
 obtain ⟨U,V,hu,ur0,hc⟩:=separate (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< W.card)
 have a:=all y hy
 obtain ⟨s,t⟩:=side.1 u.z u.hz.mem
 obtain ⟨m,sp,bt⟩:=side.2 y a.good
 have b:Agree w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have c:IsCoprime (p.r u.z) (p.wj47 y m):=bt ▸ a.rb
 have flat:p.d y u.z=0:=by
  unfold LinearJet.Pencil.d
  rw[mul_comm]
  exact u.flat y a.mem
 have H:=uez.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
 have ur:U∣p.r u.z^98000:=dvd_trans (u.u9C x ch (all y hy) hu ur0) (dvd_pow_self _ (by decide))
 have degree:=natDegree_le_of_dvd (u.u9C x ch (all y hy) hu ur0) u.hz.rn
 have led:=finance b t u.hz sp flat c (u.pr_t x hq ch) ch.rt hu hc ur degree _ H
 let M:=W.filter (udl.Bill u x U (excess v u.z))
 have sm:M⊆W:=Finset.filter_subset _ _
 have fee:∀z∈M,udl.Bill u x U (excess v u.z) z:=fun y h=>(Finset.mem_filter.mp h).2
 have no:∀z∈W\M,¬udl.Bill u x U (excess v u.z) z:=by
  intro z hz e
  obtain ⟨m,n⟩:=Finset.mem_sdiff.mp hz
  exact n (Finset.mem_filter.mpr ⟨m,e⟩)
 obtain ⟨E,subE,sizeE,pay⟩:=u.uBlk x hq ch (fun _ h=>all _ (Finset.mem_sdiff.mp h).1)
   pa bad hu ur hc led no
 have subM:M⊆W\E:=by
  intro z h
  exact Finset.mem_sdiff.mpr ⟨sm h,fun e=>(Finset.mem_sdiff.mp (subE e)).2 h⟩
 rw[Finset.card_sdiff_of_subset sm] at sizeE
 have aw:∀z∈M,u.Admit B g z:=fun _ h=>all _ (sm h)
 have diag:let D:=(x.d u.z u.hz.mem).D
   uz2 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+excess v u.z)+2*(2241+D.n0+ucL D v.t)):=by
  have small:=t.1.uu3.2.1
  have few:=t.1.uu3.2.2.1
  have hits:=ulf (x.d u.z u.hz.mem).D (u.pr_t x hq ch).tn
  have room:=led.bounds.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_⟩:=t.1
  exact u9h.uCRX short small few hits room
 have smallCount:(x.d u.z u.hz.mem).D.n0+(x.d u.z u.hz.mem).D.n1+
    (x.d u.z u.hz.mem).D.n3≤42000:=by
  have small:=t.1.uu3.2.1
  have few:=t.1.uu3.2.2.1
  omega
 have first:∀Lw⊆M,Set.InjOn u.tag47 Lw→Lw.card≤187200000000000000:=by
  intro Lw sub inj
  by_cases big:6≤ Lw.card
  ·exact (u.uAwA x hq ch pa (fun _ h=>aw _ (sub h)) big inj hu ur hc (by have:=led.bounds.1;omega) diag
    (by
     have small:=t.1.uu3.2.1
     have few:=t.1.uu3.2.2.1
     dsimp only
     intro l c _ hi
     clear * - small few hi
     omega)
    515 (by decide) (by
     have small:=t.1.uu3.2.1
     have few:=t.1.uu3.2.2.1
     dsimp only; clear * - small few;omega)
    (fun _ h=>fee _ (sub h))).trans (by
     unfold uColorLimit
     rw[if_pos smallCount]
     decide)
  omega
 obtain ⟨A,sa,sn,im⟩:=uAr4 0 (by decide) price x hq u ch M aw bad (fun y h=>gap52 y (sm h)) first
 exact ⟨E,subE.trans Finset.sdiff_subset,pay,A,sa.trans subM,by omega,im⟩
private theorem uDdP {α β:Type} [DecidableEq α] [DecidableEq β]
  (W:Finset α) (tag:α→β) (gap mass:α→ℕ) (bound:∀y∈W,mass y≤12140):
  ∃U⊆W,(∀y∈U,uASj W tag gap mass (mass y) (gap y)) ∧
     ((W\U).image tag).card≤103000000000000:=by
 let U:=W.filter fun y=>uASj W tag gap mass (mass y) (gap y)
 refine ⟨U,Finset.filter_subset _ _,fun _ h=>(Finset.mem_filter.mp h).2,?_⟩
 let H (i:ℕ):=(W\U).filter fun y=>mass y/11=i
 have small (i:ℕ) (hi:i∈Finset.range 1136):((H i).image tag).card≤90000010000:=by
  by_contra! hm
  obtain ⟨y,hy,le⟩:=Finset.exists_min_image (H i) gap
   (Finset.card_pos.mp (lt_of_lt_of_le (lt_trans (by decide) hm) Finset.card_image_le))
  obtain ⟨hy,eq⟩:=Finset.mem_filter.mp hy
  obtain ⟨hw,nu⟩:=Finset.mem_sdiff.mp hy
  apply nu
  refine Finset.mem_filter.mpr ⟨hw,H i,(Finset.filter_subset _ _).trans Finset.sdiff_subset,hm,le,?_⟩
  intro z hz
  have he:mass z/11=i:=(Finset.mem_filter.mp hz).2
  omega
 have sub:(W\U).image tag⊆(Finset.range 1136).biUnion fun i=>(H i).image tag:=by
  intro v hv
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
  have:=bound y (Finset.mem_sdiff.mp hy).1
  exact Finset.mem_biUnion.mpr ⟨mass y/11,Finset.mem_range.mpr (by omega),
   Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,rfl⟩)⟩
 have up:=Finset.sum_le_sum small
 rw[Finset.sum_const,Finset.card_range,smul_eq_mul] at up
 exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (up.trans (by decide)))
private theorem uBTG {α β:Type} [DecidableEq α] [DecidableEq β]
  {M R:Finset α} {tag:α→β} (small:(R.image tag).card≤103000000000000)
  (first:∀A⊆M,Set.InjOn tag A→A.card≤191800000000000000):
  ∀A⊆M∪R,Set.InjOn tag A→A.card≤191903000000000000:=by
 intro A sub inj
 have h:=first (A∩M) Finset.inter_subset_right
  (fun _ hx _ hy=>inj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1)
 have rs:A\M⊆R:=by
  intro y hy
  obtain ⟨ay,my⟩:=Finset.mem_sdiff.mp hy
  exact (Finset.mem_union.mp (sub ay)).resolve_left my
 have ir:Set.InjOn tag ↑(A\M):=fun _ hx _ hy=>inj (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
 have b:(A\M).card≤103000000000000:=by
  rw[←Finset.card_image_of_injOn ir]
  exact (Finset.card_le_card (Finset.image_mono tag rs)).trans small
 have:=Finset.card_inter_add_card_sdiff A M
 omega
private theorem uCRC {α β:Type} [DecidableEq α] [DecidableEq β]
  {M E U W:Finset α} {tag:α→β} (incl:U⊆W) (inclE:E⊆U) (inclM:M⊆U\E)
  (size:U.card≤M.card+E.card+200000000000)
  (small:((W\U).image tag).card≤103000000000000)
  (first:∀A⊆M,Set.InjOn tag A→A.card≤191800000000000000):
  ∃joined⊆W\E,W.card≤joined.card+E.card+200000000000 ∧
   ∀A⊆joined,Set.InjOn tag A→A.card≤191903000000000000:=by
 refine ⟨M∪(W\U),?_,?_,uBTG small first⟩
 ·intro y hy
  rcases Finset.mem_union.mp hy with a|a
  ·obtain ⟨b,c⟩:=Finset.mem_sdiff.mp (inclM a)
   exact Finset.mem_sdiff.mpr ⟨incl b,c⟩
  ·obtain ⟨b,c⟩:=Finset.mem_sdiff.mp a
   exact Finset.mem_sdiff.mpr ⟨b,fun e=>c (inclE e)⟩
 ·have dis:Disjoint M (W\U):=Finset.disjoint_left.mpr fun _ a b=>
   (Finset.mem_sdiff.mp b).2 (Finset.mem_sdiff.mp (inclM a)).1
  rw[Finset.card_union_of_disjoint dis]
  have:=Finset.card_sdiff_add_card_eq_card incl
  omega
theorem uCn2 (price:uADM)
  (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g) (ch:Chosen u g B)
  (gap52:∀z∈W,udD.G_val g.WF g.k (Az z)<81301)
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (side:uAYE x p B)
  (pa:udK.ueG S 84 f.a) (bad:∀z∈S,ubx.ufs u₀ u₁ (Az z)):
  ∃E⊆W,FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q) ∧
   ∃A⊆W\E,W.card≤ A.card+E.card+1339420000000000000 ∧
    (A.image u.tag47).card≤90000010000:=by
 by_cases many:90000010000<(W.image u.tag47).card
 case neg=>
  refine ⟨∅,Finset.empty_subset _,?_,W,by simp,by omega,le_of_not_gt many⟩
  exact ⟨∅,0,fun _=>∅,fun _=>0,fun i=>Fin.elim0 i,Finset.empty_subset _,fun i=>Fin.elim0 i,by simp⟩
 obtain ⟨U,V,hu,ur0,hc⟩:=separate (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
 have wh:g.WF≤5613981:=by
  obtain ⟨_,input⟩:=side.1 u.z u.hz.mem
  have gg:=(input.narrow).1
  rw[(x.d u.z u.hz.mem).weight] at gg
  omega
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<W.card)
 have ur:U∣p.r u.z^98000:=dvd_trans (u.u9C x ch (all y hy) hu ur0) (dvd_pow_self _ (by decide))
 obtain ⟨sm,lo,bound76,diag,cheap,led⟩:=u.uBSz x hq ch all sz wh side pa hu ur hc gap52
 let d:=x.d u.z u.hz.mem
 have cap:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact x.kcap u.z u.hz.mem i
 have bound (y:K) (_:y∈W):udl.mass g Az y≤12140:=by
  apply ((udl.mass_low (g:=g) (y:=y) Az).trans (ucg.ueQ d cap).1.ge).trans
  exact (Nat.le_add_right _ _).trans lo
 obtain ⟨Low,lowSub,lowCut,small⟩:=uDdP W u.tag47 (fun y=>(udl.gap u y).natDegree)
  (udl.mass g Az) bound
 obtain ⟨E,subE,M,subM,ms,pay,fee⟩:=udl.uDax u x led hq win wh
  (fun y h=>⟨u.uCHs (all y (lowSub h)).mem,lowCut y h⟩)
  (fun y h=>gap52 y (lowSub h)) (fun y h=>all y (lowSub h)) pa rfl lowSub
 have mW:M⊆W:=subM.trans (Finset.sdiff_subset.trans lowSub)
 have first:∀Lw⊆M,Set.InjOn u.tag47 Lw→Lw.card≤191800000000000000:=by
  intro Lw sub inj
  by_cases big:6≤ Lw.card
  ·exact (u.uAwA x hq ch pa (fun _ h=>all _ (mW (sub h))) big inj hu ur hc
      bound76 diag cheap 504 (by decide) (fun _=>le_rfl) (fun _ h=>fee _ (sub h))).trans
      (by unfold uColorLimit;split_ifs <;> decide)
  omega
 obtain ⟨joined,sy,ny,iy⟩:=uCRC lowSub subE subM ms small first
 have yW:joined⊆W:=sy.trans Finset.sdiff_subset
 obtain ⟨A,sa,sn,im⟩:=uAr4 4703000000000000 (by decide) price x hq u ch joined (fun _ h=>all _ (yW h)) bad (fun y h=>gap52 y (yW h)) iy
 exact ⟨E,subE.trans lowSub,pay,A,sa.trans sy,by omega,im⟩
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthPrSelect48

section UnitGroupOfFourthPrMain47
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ube u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open uby (denominator)
open ucD.uc3 (upa)
set_option maxHeartbeats 2000000
open ub2 ub2.ubr ub2.ubr.LinearJet.Pencil.Reduced.uez
theorem uA9E [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (cut T₀ U:K[X]) (cn:cut≠0) (tn:T₀≠0) (un:U≠0)
  (input:NativeInputs A r)
  (low:D.n0+D.n1≤19610)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤317720000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤321267000+1145*(D.n3:ℤ))
  (fitCase:(FitsBare69 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∧ (((Fits60 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∨ T60.u9Z A B r) ∧ ¬T60.uoJ A B r) ∨ T60.uoJ A B r)))
  (extra65:StableGuard63 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (bad:¬ujH D) (zero:A.secondPhi B=0) (moved:∀data:A.TerminalData B r,um0 data cut (T₀^2*U) T₀)
  (degree:U.natDegree≤cut.natDegree)
  (ix sl:ℕ) (e:uj3 D ix) (si:sl ≤ ix)
  (ht:(denominator (D.gj 2)).natDegree+4*T₀.natDegree≤(D.gj 2).natDegree)
  (ha:(D.gj 2).natDegree+4*ix+sl+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.W_F)
  (hm:spatialDegree (udG p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.W_F:ℤ)-5242874))
  (tail:1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(ucu.nativeExceptional D:ℤ)<294803000000)
  :
  upa D cut T₀ U ix:=by
 have no:¬ terminalPrices (terminalCoordinates A B r)
   ((denominator (D.gj 2)).natDegree:ℚ):=by
  intro obj
  apply bad
  unfold terminalPrices directObjective leadingObjective uhL at obj
  simp only[terminalCoordinates] at obj
  unfold ujH
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only[h₁]
  ·right; left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only[h₂]
  ·iterate 10 right
   left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only[h₃]
 obtain ⟨fit65,path69⟩:=fitCase
 have cheap:uhL (terminalCoordinates A B r)
   ((denominator (D.gj 2)).natDegree:ℚ)<292608 :=
  lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=uAHe (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
        1000*x 1+1300*(2*x 4+x 5)≤317720000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
        1000*x 1+1317*(x 4+x 5)≤321267000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have core:BareCore69 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ):=
  ⟨rows,hz,hshort,htight,cheap,lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
   lt_of_not_ge (fun h=>no (Or.inl h))⟩
 have ta:Move48.tail51 (terminalCoordinates A B r)
   ((denominator (D.gj 2)).natDegree:ℚ) (ucu.nativeExceptional D):=by
  refine ⟨by positivity,?_⟩
  have c:=Int.cast_lt (R:=ℚ).mpr tail
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have mv:MoveBare69 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
   (ucu.nativeExceptional D) cut.natDegree T₀.natDegree U.natDegree ix sl (ucD.uc3.ukt D cut T₀ U):=
  ⟨core,ta,uCad e data input,by positivity,by positivity,by positivity,
   by positivity,by exact_mod_cast si,
   by simp only[terminalCoordinates];exact_mod_cast ht,
   by simp only[terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr ha;push_cast at xx;linarith only[xx],
   by simp only[terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr hb;push_cast at xx;linarith only[xx],
   by simp only[terminalCoordinates];have xx:=Int.cast_le (R:=ℚ) |>.mpr hm;push_cast at xx ⊢;exact xx,
   by positivity,by unfold ucD.uc3.ukt;exact_mod_cast Nat.le_add_left (U.natDegree+9*T₀.natDegree) (back49 D cut T₀ U)⟩
 have cross3:1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)<282908000000:=by
  by_contra! h
  apply bad
  unfold ujH
  iterate 3 right
  left
  have ee:=Int.natCast_nonneg (ucu.nativeExceptional D)
  linarith only[h,ee]
 have spend:Price72 ((terminalCoordinates A B r) 1) ((terminalCoordinates A B r) 4)
   ((terminalCoordinates A B r) 5) ((terminalCoordinates A B r) 6)
   cut.natDegree T₀.natDegree U.natDegree ix (ucD.uc3.ukt D cut T₀ U) (ubQ.ukG T₀):=by
  rcases path69 with ⟨fitFull,nb⟩|hp
  ·obtain ⟨cor,extra⟩:=(uBPA cut (T₀^2*U) T₀ tn cn (mul_ne_zero (pow_ne_zero _ tn) un) moved input zero nb short39 tight42 extra65 (by by_contra h;exact bad (uATH A B r h))).resolve_left no
   rw[natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at extra
   push_cast at extra
   apply Price72.monoBack (back:=(ujD D cut (T₀^2*U):ℚ)) (by
     apply Nat.cast_le.mpr
     unfold ucD.uc3.ukt back49
     omega)
   have special73 (route:T60.u9Z A B r) :
       Price72 ((terminalCoordinates A B r) 1) ((terminalCoordinates A B r) 4)
        ((terminalCoordinates A B r) 5) ((terminalCoordinates A B r) 6)
        cut.natDegree T₀.natDegree U.natDegree ix (ujD D cut (T₀^2*U):ℚ) (ubQ.ukG T₀):=by
    have sp73:=route.2.2 cut (T₀^2*U) T₀ tn cn (mul_ne_zero (pow_ne_zero _ tn) un) moved
    dsimp only at sp73
    rw[natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at sp73
    push_cast at sp73
    have free (d:A.TerminalData B r):um0 d 1 1 1:=by
     intro x m kind site pr
     left
     simp[planeMap]
    have ws:=route.2.2 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
    dsimp only at ws
    simp only[natDegree_one,Nat.cast_zero,ubQ.ukG,Nat.zero_sub,mul_zero] at ws
    have mv':=mv.withCorrection cor (raw:=(ujD D cut (T₀^2*U):ℚ)) (by positivity)
    exact uCYG (uAig input zero) extra65 (stf128 (uAig input zero) extra65 mv'.core.uii route.1 route.2.1 ws)
     mv' (by exact_mod_cast degree) (by positivity)
     (by exact_mod_cast (show ubQ.ukG T₀≤50*T₀.natDegree by unfold ubQ.ukG;omega))
     route.1 route.2.1 sp73
   rcases fitFull with fitFull|route
   ·rcases extra with extra|route
    ·exact uDdD (x:=terminalCoordinates A B r) (boost:=ubQ.ukG T₀)
       (z:=((denominator (D.gj 2)).natDegree:ℚ))
       (uAig input zero) extra65 fitFull (by simp only[terminalCoordinates];exact_mod_cast low)
       (by simp only[terminalCoordinates];exact_mod_cast cross3) (mv.withCorrection cor (by positivity)) (by exact_mod_cast degree) (by positivity) (by
         exact_mod_cast (show ubQ.ukG T₀≤50*T₀.natDegree by unfold ubQ.ukG;omega)) extra
    exact special73 route
   exact special73 route
  ·have pay:=hp cut (T₀^2*U) T₀ tn cn (mul_ne_zero (pow_ne_zero _ tn) un) moved
   rw[natDegree_mul (pow_ne_zero 2 tn) un,natDegree_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at pay
   apply Price72.uAZ9 (by positivity)
   exact T60.MoveProof69.price extra65 fit65 mv (by exact_mod_cast degree) pay (by
     apply Nat.cast_le.mpr
     unfold ucD.uc3.ukt back49
     omega)
 refine ⟨?_,?_,?_,?_,?_⟩
 ·simpa only [terminalCoordinates,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using spend
 ·simpa only [terminalCoordinates] using fit65.area
 ·simpa only [terminalCoordinates] using fit65.low
 ·simpa only [terminalCoordinates,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using fit65.range
 ·have hsz:=fit65.size
  simp only[terminalCoordinates,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] at hsz
  have hle:((denominator (D.gj 2)).natDegree:ℚ)+4*(ix:ℚ)+5242874≤D.W_F:=by
   exact_mod_cast (show (denominator (D.gj 2)).natDegree+4*ix+5242874≤D.W_F by omega)
  linarith only[hsz,hle]
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 900000
open ucD.uc3 (upa u9v)
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
open ucl ucl.u9d
local notation "L₀" => AlgebraicClosure K
open ube
variable {p} {z y:K} {m n:K[X]}
private theorem step48 (a b w i:ℕ)
  (ha:a+4*i+5242874≤ w) (hb:b+2*i+2+5242874≤2097152+w):
  let sl:=min i (min (w-(a+4*i+5242874)) (2097152+w-(b+2*i+2+5242874)))
  a+4*i+sl+5242874≤ w∧b+2*i+sl+2+5242874≤2097152+w:=by
 dsimp only
 omega
open Reduced.uez
theorem Spec47.uCSJ [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] {s:ubh D} {wR:f.Rich}
  (b:Reduced.Equiv.Agree wR y s) (h:uqd s) (g:p.Good y)
  (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
  {T₀ U V:K[X]} (tp:uh7 D T₀) (cp:IsCoprime (p.r y) T₀)
  (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^98000)
  (degree:U.natDegree≤(p.r y).natDegree)
  (ix:ℕ) (e:uj3 D ix)
  (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
  (tail:1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(ucu.nativeExceptional D:ℤ)<294803000000)
  :upa D (p.r y) T₀ U ix:=by
 obtain ⟨u,v,w,R,T,A,B,input,sh,tg,bad,zero,extra65,fit65,⟨data⟩⟩:=uAiY h
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn y g.mem)
 have moved (d:A.TerminalData B w):um0 d (p.r y) (T₀^2*U) T₀:=by
  apply a.uDhF b input d g flat c tp.tn cp hu cv du
  intro x h kind site pr hx
  exact tp.price d input.p0 input.bn input.qn input.p2 input.q2 input.r2 x h kind site pr
 obtain ⟨_,_,a0,b0,e0,_⟩:=tp.charges
 have ht:=u7o (D:=D) (T₀:=T₀) ⟨a0,e0⟩
 let sl:=uhK D ix
 obtain ⟨la,lb⟩:=step48 _ _ _ _ ha hb
 have det:=det_cap input data ix sl la lb
 exact uA9E _ _ _ g.rn tp.tn un input (by have:=h.uu3.2.1;omega) sh tg fit65 extra65 bad zero moved
  degree ix sl e (min_le_left _ _) ht la lb det tail
theorem uAWQ [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]:u9v:=by
 intro D s h
 obtain ⟨p,q,r,R,T,A,B,input,sh,tg,bad,zero,extra65,fit65,⟨data⟩⟩:=uAiY h.1
 have moved (d:A.TerminalData B r):um0 d 1 (1^2*1) 1:=by
  intro x m kind site pr
  left
  simp[planeMap]
 have e:=(urt.uAXw D).1
 obtain ⟨la,lb⟩:=step48 _ _ _ 0 e.1 e.2.1
 have det:=det_cap input data _ _ la lb
 have ht:=(u7o (D:=D) (T₀:=1) (by simp))
 exact (uA9E _ _ _ one_ne_zero one_ne_zero one_ne_zero input
  (by have:=h.1.uu3.2.1;omega) sh tg fit65 extra65 bad zero moved
  le_rfl 0 _ e (min_le_left _ _) ht la lb det h.2).paid
end Pencil
end LinearJet
end
end ubr
end
section
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
open unc
variable {B:K→ K[X]}
namespace Equiv
variable {U:Finset K}
open udK
private theorem uBOJ {k:ℕ} {u:K→ K[X]} (h:ueG S k u):
  ueG S k (fun z=>hasseDeriv 2 (u z)):=by
 intro n
 obtain ⟨p,hp,e⟩:=h (n+2)
 refine ⟨C (((n+2).choose 2:ℕ):K)*p,natDegree_mul_le.trans (by simpa using hp),?_⟩
 intro z hz
 simp only[hasseDeriv_coeff,eval_mul,eval_C,e z hz]
private noncomputable def uAXU (κ a b c r s:K[X]):=
 op a κ (Ndom*(b*(a*r+b*s)^2+c*((a*b).derivative)^2))
private theorem uDdc {a b c r s:K→ K[X]} (κ:K[X])
  (ha:ueG S 84 a) (hb:ueG S 84 b) (hc:ueG S 84 c)
  (hr:ueG S 84 r) (hs:ueG S 84 s):
  ueG S 588 (fun z=>uAXU κ (a z) (b z) (c z) (r z) (s z)):=by
 have K0:=ueG.const (S:=S) κ
 have D0:=ueG.const (S:=S) Ndom
 have uq:=(ha.mul hb).deriv
 have l:=(ha.mul hr).add (hb.mul hs)
 have w:=D0.mul ((hb.mul (l.pow 2)).add (hc.mul (uq.pow 2)))
 exact (((ha.pow 2).mul (uBOJ w)).add
  (((ha.mul ha.deriv).add (K0.mul (ha.pow 2))).mul w.deriv)).add
  ((((ha.mul (uBOJ ha)).add (ha.deriv.pow 2)).add ((K0.mul ha).mul ha.deriv)).mul w)
private theorem uDdb (σ:ubh D):
  (D.gj 2*D.gj 1).derivative*σ.R =
   (σ.p.comp (X^2))*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
 have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 have a:=uk2 σ 1
 have b:=uk2 σ 2
 rw[derivative_mul] at a b ⊢
 unfold Mi
 linear_combination D.gj 2*a+D.gj 1*b-two*(D.gj 1*D.gj 2*σ.R.derivative)
private theorem uDdd (σ:ubh D) (κ:K[X]):
  ((σ.p.comp (X^2))^2)*uAXU κ (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 1) (Mi D 2) =
   ((D.gj 2*D.gj 1).derivative)^2*OpSite σ κ:=by
 unfold uAXU OpSite
 rw[←ukk _ _ _ _ (uc9 _)
    (by rw[ulk,uif,zero_pow (by decide:2≠0)]),
   ←ukk _ _ _ _ (uc9 _)
    (by rw[ulk,ukK,zero_pow (by decide:2≠0)])]
 apply congrArg (op _ _)
 have he:=congrArg (fun x:K[X]=>x^2) (uDdb σ)
 linear_combination -Ndom*(D.gj 1)*he
private noncomputable def uAXT (g:Model u₀ u₁ q) (κ:K[X]) (t:K):=
 uAXU κ (((g.F.coeff 1).coeff 4).map (evalRingHom t))
  (((g.F.coeff 1).coeff 2).map (evalRingHom t))
  (((g.F.coeff 1).coeff 0).map (evalRingHom t))
  (((g.F.coeff 0).coeff 2).map (evalRingHom t))
  (((g.F.coeff 0).coeff 4).map (evalRingHom t))
private theorem uBOK {z:K} {V:K[X]} {A:Finset I} (d:NativeAt g z V A)
  (σ:ubh d.D) (κ:K[X]):
  ((σ.p.comp (X^2))^2)*uAXT g κ z =
   ((d.D.gj 2*d.D.gj 1).derivative)^2*OpSite σ κ:=by
 have E:=uDdd σ κ
 rw[(u4g d 2).1,(u4g d 1).1,(u4g d 0).1,
  (u4g d 1).2,(u4g d 2).2] at E
 rw[(u4g d 2).1,(u4g d 1).1]
 exact E
theorem uDdX (hq:q=1∨q=2) (win:ResidualWindow g) (many:1000≤ U.card)
  (gs:∀y∈U,upe g P Az (@unx) y) (z:K):
  ¬ upe g P Az (@ui1) z:=by
 rintro ⟨d,σ,f,_⟩
 have vanish (y:K) (hy:y∈U):uAXT g f.κ y=0:=by
  obtain ⟨dy,sy,⟨p,q,r,R,T,A,B,inp,_⟩,_⟩:=gs y hy
  have H:=udK.uArt sy f.κ f.mh R T inp.norm
  have e:=uBOK dy sy f.κ
  rw[H,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (uiH sy))
 let T:=insert z U
 have par:ueG T 588 (uAXT g f.κ):=
  uDdc f.κ (uAA4 hq win 1 4 T) (uAA4 hq win 1 2 T)
   (uAA4 hq win 1 0 T) (uAA4 hq win 0 2 T) (uAA4 hq win 0 4 T)
 have pz:=par.interpolate (Finset.subset_insert z U) (by omega) z (Finset.mem_insert_self _ _)
 have ez:uAXT g f.κ z=0:=pz.trans (Finset.sum_eq_zero fun y hy=>by rw[vanish y hy,mul_zero])
 have e:=uBOK d σ f.κ
 rw[ez,mul_zero,←f.q2,f.oe] at e
 exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ f.qn))
  (mul_ne_zero (pow_ne_zero _ (udS _)) f.en) e.symm
end Equiv
end LinearJet.Pencil.Reduced
section
open LinearJet.Pencil.Reduced
theorem uArw (price:Equiv.uADM) (finance:LinearJet.Pencil.uAYq)
  (hq:q=1∨q=2) (win:ResidualWindow g) (rate cap:ℕ)
  (W:Finset K) (large:10000000000000000≤ W.card)
  (gap52:∀z∈W,udD.G_val g.WF g.k (Az z)<81301)
  (bad:∀z∈W,ubx.ufs u₀ u₁ (Az z))
  (stable49:∃nn:ℕ,∀ z∈W,∀ d:NativeAt g z (P z) (Az z),
   (uby.denominator (d.D.gj 2)).natDegree=nn)
  (side:((∀z∈W,upe g P Az (@unx) z) ∧
    rate=1700000000000000000∧cap=5929000000000000000) ∨
   ((∀z∈W,upe g P Az (@ui1) z)∧rate=280000000000000000∧cap=5929000000000000000)):
  FamilyPayment u₀ u₁ q W P Az (cap*q):=by
 obtain ⟨A,card,clean⟩:=N47.uAak g win.lower win.weightCap
 let T:=W \ A
 have t:T⊆W:=Finset.sdiff_subset
 have tc:W.card≤ T.card+21000000000:=by
  have:=Finset.le_card_sdiff A W
  unfold T
  omega
 have lab:((∀z∈T,upe g P Az (@unx) z)∧rate=1700000000000000000) ∨
   ((∀z∈T,upe g P Az (@ui1) z)∧rate=280000000000000000):=
  side.imp (fun a=>⟨fun z h=>a.1 z (t h),a.2.1⟩) (fun a=>⟨fun z h=>a.1 z (t h),a.2.1⟩)
 obtain ⟨f,hard,wide,l,w,x,al⟩:=uCoA hq win (Finset.card_pos.mp (by omega:0< T.card))
  (fun z hz=>clean z (Finset.mem_sdiff.mp hz).2) rate lab
 obtain ⟨nn,stable⟩:=stable49
 have uni49: ∃den:ℕ,∀z∈T,(uby.denominator (f.a z)).natDegree=den:=by
  refine ⟨nn,?_⟩
  intro z hz
  rw[x.a z hz]
  exact stable z (t hz) (x.d z hz)
 have lin:=f.uCHO hard wide l hq (by omega) uni49
 obtain ⟨U,sub,k,loss,⟨j⟩⟩:=f.linearJet hq (by omega) lin
 have hd:=hard.restrict sub
 have wd:=wide.restrict sub
 let a:=x.restrict sub
 obtain ⟨p⟩:=j.pencil hd (by omega)
 have pa:udK.ueG U 84 (f.restrict sub).a:=
  l.elim (fun h=>(h.restrict sub).1) (fun h=>(h.restrict sub).1)
 obtain ⟨u⟩:=p.flatFamily hd pa hq (by omega)
 obtain ⟨v⟩:=p.reduced
 obtain ⟨B,hb,hside⟩:=reserve a p rate
  (al.imp (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩) (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩))
 obtain ⟨r,ch⟩:=v.uBdV _ wd hq u a pa B hb
 obtain ⟨M,subm,d,ok⟩:=r.admit hq wd ch
 have wu:M⊆U:=fun z h=>(r.good z (subm h)).mem
 have ws:M⊆W:=(wu.trans sub).trans t
 have cut:W.card≤ M.card+1000000000000:=by have:=r.loss;omega
 have pay {D F:Finset K} (sb:D⊆M)
   (e:F.card≤D.card+1339420000000000000+1000000000000)
   (pool:(D.image r.tag47).card≤90000010000):
   FamilyPayment u₀ u₁ q F P Az (1349000000000000000*q):=by
  have h:=r.pool60 a hq (fun z hz=>bad z (t (sub hz))) ch (fun y hy=>ok y (sb hy)) pool
  apply uwE
  clear * - h e hq
  rcases hq with rfl|rfl<;>omega
 rcases hside with ⟨gs,rg⟩|⟨az,ra⟩
 ·have bc:cap=5929000000000000000:=by rcases side with h|h<;>omega
  rw[bc,show 5929000000000000000*q=4580000000000000000*q+1349000000000000000*q by omega]
  by_cases sz:6≤ M.card
  case neg=>
   apply uwE
   rcases hq with rfl|rfl<;>omega
  obtain ⟨E,subE,pE,D,sb,skin,pool⟩:=r.uCn3 price finance a hq win ch (fun z hz=>gap52 z (ws hz)) ok sz gs pa (fun z hz=>bad z (t (sub hz)))
  have ew:E⊆W:=subE.trans ws
  refine uAES ew pE (pay (sb.trans Finset.sdiff_subset) ?_ pool)
  have:=Finset.card_sdiff_add_card_eq_card ew
  omega
 ·have bc:cap=5929000000000000000:=by rcases side with h|h<;>omega
  rw[bc,show 5929000000000000000*q=4580000000000000000*q+1349000000000000000*q by omega]
  by_cases sz:6≤ M.card
  case neg=>
   apply uwE
   rcases hq with rfl|rfl<;>omega
  obtain ⟨E,subE,pE,D,sb,skin,pool⟩:=r.uCn2 price a hq win ch (fun z hz=>gap52 z (ws hz)) ok sz az pa (fun z hz=>bad z (t (sub hz)))
  have ew:E⊆W:=subE.trans ws
  refine uAES ew pE (pay (sb.trans Finset.sdiff_subset) ?_ pool)
  have:=Finset.card_sdiff_add_card_eq_card ew
  omega
end
section
open LinearJet.Pencil.Reduced uc3
theorem uA3R [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]:LinearJet.Pencil.uAYq:=by
 intro D S q f j p z y m s w b h g sp flat c T₀ U V tp cp hu cv du degree ix H
 exact sp.uCSJ b h.1 g flat c tp cp hu cv du degree _ H H.1 H.2.1 h.2
theorem uBd1 [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]:uAQj:=by
 constructor
 ·intro u₀ u₁ q hq g win P Az V n gs
  exact Equiv.uDdX hq win n gs
 refine ⟨uc3.uDKA LinearJet.Pencil.uAWQ,?_⟩
 intro u₀ u₁ q hq g win S P Az _ gap52 ⟨nn,stable⟩ bad W sub large cap side
 rcases side with ⟨gl,rfl⟩|⟨ab,rfl⟩
 ·exact uArw (@uc3.uAUb LinearJet.Pencil.uAWQ) uA3R hq win
   1700000000000000000 5929000000000000000 W large (fun z hz=>gap52 z (sub hz)) (fun z hz=>bad z (sub hz)) ⟨nn,fun z hz=> stable z (sub hz)⟩ (Or.inl ⟨gl,rfl,rfl⟩)
 ·exact uArw (@uc3.uAUb LinearJet.Pencil.uAWQ) uA3R hq win
   280000000000000000 5929000000000000000 W large (fun z hz=>gap52 z (sub hz)) (fun z hz=>bad z (sub hz)) ⟨nn,fun z hz=> stable z (sub hz)⟩ (Or.inr ⟨ab,rfl,rfl⟩)
end
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitGroupOfFourthPrMain47

section UnitScalarTickets65
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucb ubQ ubQ.ub2
open ubw ucZ udR
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
variable {D:ubN}
set_option maxHeartbeats 2000000
open ubr
private theorem uDKG (gprice:u9v) {D:ubN} (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (rt:uADc D)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061≤((uff D (P y) 1 1)\C).card+(l+2241))
  (signal:∀y∈U,uzw D (uff D (P y) 1 1))
  (sm:C.card≤D.n0) (none:C.card=0) (nl:l=0):
  U.card≤8000000000000000:=by
 exact uAUb gprice ct cap rt U P inj deg graph l C loC fits signal sm _
   (uAnC (by omega) (by omega) (by omega))

open udD (G_val)
open ubQ in
def uAon:Prop:=
 ∀ {u:I→ K} (f:Model u (fun _=>0) 1) (U:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
  5242874≤f.WF → (∀z y,ubu f.F z=ubu f.F y) → 21000000000<U.card →
  (∀z∈U,G_val f.WF f.k (Az z)<81301) →
  (∀z∈U,∃d:NativeAt f z (P z) (Az z),∃s:ubh d.D,
   (∀i,d.D.k i≤3)∧(unx s∨ui1 s)) →
  (U.image P).card<8000000000000001
theorem uDKB (gprice:u9v):uAon:=by
 intro u g U P Az low same many gap63 live
 have cap:g.WF≤5667430:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain ⟨d,s,_,t⟩:=live j hj
  have ar:Area d.D:=by
   rcases t with t|t
   ·exact Area.g47 t.1 t.2
   exact Area.ab47 t
  have ht:=ar.cap
  unfold N47.H at ht
  rw[d.weight] at ht
  omega
 obtain ⟨A,b,c⟩:=N47.uAak g low cap
 obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain ⟨d,s,ds,side⟩:=live z hz
 have ct:=N47.uAab d (c z cz)
 have each (y:K) (hy:y∈U):
   (P y).natDegree≤1048575 ∧
   (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative∧d.D.f1.eval (P y)≠0) ∧
   1479061≤((uff d.D (P y) 1 1)\(∅:Finset I)).card+2241:=by
  obtain ⟨e,_,_⟩:=live y hy
  rw[←e.message]
  have hh:d.D.F=e.D.F:=d.contact.trans ((same z y).trans e.contact.symm)
  refine ⟨e.D.hPdeg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold ubN.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold ubN.f1
    rw[hh]
   rw[h0,h1]
   refine ⟨?_,e.D.u0K⟩
   have h:=ugW.uADp e.D
   rw[mul_comm]
   exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆uff d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1476820≤e.D.Az.card:=e.D.hAz_card
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have sig63:∀y∈V,uzw d.D (uff d.D (P y) 1 1):=by
  intro y hy
  obtain ⟨e,_,_⟩:=live y (sub hy)
  refine uAe8 d.D (Az y) _ ?_ ?_ ?_
  ·rw[←e.fitSet];exact e.D.hAz_card
  ·rw[d.weight,d.orders];exact gap63 y (sub hy)
  intro i hi _
  rw[←e.message]
  rw[←e.fitSet] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
    rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=uDKG gprice ct ds ⟨s,side⟩ V P inj (fun y h=>(each y (sub h)).1)
  (fun y h=>(each y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(each y (sub h)).2.2)
  sig63 (by simp) (by simp) rfl
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
theorem uDKF [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] : uAon :=
 uDKB ubQ.ub2.ubr.LinearJet.Pencil.uAWQ
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end UnitScalarTickets65
