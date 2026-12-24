import ProximityPrize.SubmissionBinaryLower.FlexTotal60

set_option Elab.async false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {m:Measure L} {g B:L[X][X]} {d e:ℕ}
section
theorem topRich60 (m:Measure L) {p:L[X]} (low:p.eval 0=0):
  richV m (ι p) 1:=by
  have a:X^1∣p:=by simpa using dvd_iff_isRoot.mpr (show p.IsRoot 0 from low)
  simpa only [Nat.cast_one] using atLeast m a
theorem topSum60 [Infinite L] (h:Fac m g d) (gd:g.natDegree=d)
  (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0):
  1≤∑i,min 1 (m.val (h.α i).y):=by
  have gn:g≠0:=by intro e;rw[e,Polynomial.map_zero] at pr;contradiction
  have cn:g.coeff d≠0:=by rw[←gd];exact leadingCoeff_ne_zero.mpr gn
  have k:=topRich60 m low |>.val (inj0 cn)
  have n:=inj0 cn
  have eq:=h.anyValue 1 0
  simp only[form_far,coeff_map,one_mul,zero_mul,sub_zero] at eq
  rw[eq] at n k
  have pn:=right_ne_zero_of_mul n
  have yn:=Finset.prod_ne_zero_iff.mp pn
  rw[m.prod h.nz pn,h.noCost gd.le pr,zero_add,richV.prod_val _ _ yn] at k
  by_cases big:∃i,1≤m.val (h.α i).y
  ·obtain ⟨i,hi⟩:=big
   have b (j:Fin d) (_:j∈Finset.univ):0≤min 1 (m.val (h.α j).y):=
    le_min zero_le_one ((h.α j).oky.val (yn j (Finset.mem_univ _)))
   exact (le_min le_rfl hi).trans (Finset.single_le_sum b (Finset.mem_univ _))
  push Not at big
  simpa only [fun i=>min_eq_right (big i).le] using k
theorem topFee60 (u:Pair m) (low:(B.coeff e).eval 0=0) (tp:0≤m.val u.y)
  (ne:form (B.map ι) e u.x u.y≠0):
  min 1 (m.val u.y)≤m.val (form (B.map ι) e u.x u.y):=by
  refine richV.val ?_ ne
  unfold form
  refine richV.sum _ fun i hi=>?_
  rw[coeff_map]
  have x0:richV m (u.x^i) 0:=by simpa using u.okx.pow i
  by_cases j:i=e
  ·subst i
   rw[Nat.sub_self,pow_zero,mul_one]
   exact ((topRich60 m low).mul x0).mono (by simp)
  have h:=Finset.mem_range.mp hi
  have yt:richV m (u.y^(e-i)) (min 1 (m.val u.y)):=by
   have w:(1:ℝ)≤((e-i:ℕ):ℝ):=by exact_mod_cast (show 1≤e-i by omega)
   exact ((show richV m u.y (m.val u.y) from .inr le_rfl).pow (e-i)).mono
    ((min_le_right _ _).trans (le_mul_of_one_le_left tp w))
  exact ((richV.pol m _).dot x0).dot yt
theorem apart60 (a b:Point m) (pos:0<m.val a.pt.y)
  (hz:b.pt.y≠0∧m.val b.pt.y=0):¬0<a.depth b:=by
   intro h
   let r:Point m:=⟨far m,1,one_pos⟩
   have ra:0<r.depth a:=by
    rw[Point.near]
    simp only[r,far,Pair.det,one_mul,zero_mul,sub_zero]
    exact .inr pos
   have rb:0<r.depth b:=(lt_min ra h).trans_le ((Point.paths m).tree r a b)
   rw[Point.near] at rb
   simp only[r,far,Pair.det,one_mul,zero_mul,sub_zero] at rb
   exact (lt_irrefl 0) ((rb.resolve_left hz.1).trans_le hz.2.le)
namespace Inputs
variable {I:Type} {P Q:I→ L[X]} {a k M:I→ℕ}
theorem saveFar60 [Infinite L] (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
  (h:Fac m g d) (r:Covers h) {R:ℝ} (rp:0< R) (mr:∀i,(M i:ℝ)≤ R)
  (low:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0) (j:Fin d):
  (Point.paths m).hit (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) (h.points R rp j)
   (m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y)) (Fin e):=by
  by_cases p:0<m.val (h.α j).y
  case neg=>
   obtain ⟨b,β,bn,ask,price⟩:=v.chargeRoot m pos h r rp mr j
   exact ⟨b,β,bn,ask,price.trans (by linarith only[min_le_right (1:ℝ) (m.val (h.α j).y),le_of_not_gt p])⟩
  let s:Point m:=⟨seed m 0,1,one_pos⟩
  have sp:s.pt.y≠0∧m.val s.pt.y=0:=⟨one_ne_zero,richV.one m⟩
  have so:¬0<(h.points R rp j).depth s:=apart60 _ _ p sp
  have nz:(Point.paths m).d (h.points R rp j) s=0:=le_antisymm (le_of_not_gt so) ((Point.paths m).nn _ _)
  refine ⟨0,fun _=>s,le_rfl,fun i e=>(apart60 (h.points R rp j) (v.tag m pos i) p
     (normalized m (qu i)) e).elim,?_⟩
  simp only[nz,Finset.sum_const_zero,add_zero,sub_nonneg]
  exact topFee60 _ low p.le ((credit h r v.bd v.rn).1 j)
end Inputs
end
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem tangentFarPos60 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,p i≤ M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0≤(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn vn) ex (v.saveFar60 m pos h r rp mr top qu)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov:=trial.covered v.pq pm η
 rw[eq] at cov ⊢
 refine tangent (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ (trial.upper v m pos h rp vn ln lu) ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  rw[Finset.sum_sub_distrib]
  linarith only[eq,topSum60 h gd pr low]
theorem tangentFar60 [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,p i≤ M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw[ks,zero i hi] at hc
  simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).tangentFarPos60 (fun i=>i.property) (fun i=>pm i) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) gd pr low top (fun i=>qu i) η z le
end Inputs
section
open B6401ContactKerD B6407Prefix Sections51.Grove
variable {I:Type} [Fintype I] [Infinite L] {P Q:I→ L[X]}
namespace Outside
theorem billedFar60 {v:ℕ} (pos:0< Fintype.card I)
  (lo:13≤ e) (hi:e≤15) (hd:g.natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant g B 4 e ≠0) (hn:g.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (qu:∀i,(Q i).eval 0≠0)
  (fn:∀i,form g 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form g 4 (P i) (Q i))+2*v) ∣form B e (P i) (Q i))
  (low:(g.coeff 4).eval 0=0) (top:(B.coeff e).eval 0=0):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form g 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(zFlex60 e/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant g B 4 e)-3*(zFlex60 e/n)^2*(∑i,∑j,kernel P Q M i j)≤ -1:=by
  intro n a M
  have re:Repair g B e P Q a (fun _=>0) 0 (2*v) 0 0:=
   ⟨.inl (fun _=>rfl),hd,bd,rn,.inl hn,fun p=>⟨rfl,vp (by omega)⟩,qn,
    fun i=>.inr (qu i),fn,fun i=>rfl,raw,fun h=>by omega⟩
  have cap (i:I):3*a i+2*v+0*0≤ M i:=by simp[M,capV]
  have data:Inputs g B 4 e P Q a (demand a (fun _=>0) (2*v) 0) M:=by
   simpa only [pow_zero,C_1,one_mul] using re.inputs cap
  have fr (hv:0<2*v):B.map (evalRingHom 0)≠0∧Seal g B 4 e P Q a (demand a (fun _=>0) (2*v) 0):=by
   refine ⟨vp (by omega),?_⟩
   intro i
   refine ⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*a j+demand a (fun _=>0) (2*v) 0 j=3*a j+2*v by unfold demand;omega]
   exact raw j
  have q:=data.tangentFar60 (fun i=>Nat.zero_le _) re.trial (V:=2*v) (c:=0) (fun i=>rfl) fr
    hd hn low top qu 0 (zFlex60 e/n) (by norm_num)
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have w:=fee63 (n:=n) (z:=zFlex60 e) (a:=∑i,(a i:ℝ)) (b:=∑i,(a i:ℝ)) (c:=0) (t:=0) (v:=v)
    (K:=∑i,∑j,kernel P Q M i j) (by unfold n;exact_mod_cast pos) (.inl ⟨rfl,rfl⟩) lo hi 0 (2*v) 0
    (by simp) (.inr rfl) (by omega) (R:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1)
    (S:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1) (by simp) (by simpa only [Nat.sub_zero,n] using q)
  simp only[Nat.cast_zero,mul_zero,add_zero] at w
  linarith only[w]
end Outside
namespace Frame
variable {w G H J:ℕ} {h:L[X][X]} (f:Frame w G H J e g h B P Q)
include f in
theorem far60 (pos:0< Fintype.card I) (lo:13≤ e) (hi:e≤15) (x:Option L)
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (qu:∀i,(dn Q x i).eval 0≠0)
  (low:((chart w H h x).coeff 4).eval 0=0) (top:((chart w J B x).coeff e).eval 0=0)
  (prim:(chart w H h x).map (evalRingHom 0)≠0)
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  let n:ℝ:=Fintype.card I
  6*(zFlex60 e/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
   varRes w H J e h B x-3*(zFlex60 e/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)≤ -1:=by
  have n:=chart_ne f.hSheet.gn w H x
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  unfold metric
  rw[pe]
  exact Outside.billedFar60 pos lo hi hd bd rn prim (f.posPrim x)
    (fun i=>uni_ne (f.sheet.qn i) _ _) qu fn raw low top
end Frame
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
theorem topDiv60 {h f B g:BiPoly L} (j:Jet51 h f B g)
  (hd:h.natDegree=4) (fd:f.natDegree≤5) (bd:B.natDegree≤13)
  (ad:g.natDegree=0) (mid:∃b:L[X],b≠0∧hasseDeriv 2 h=C b):
  h.coeff 4∣B.coeff 13:=by
  obtain ⟨b,_,hy⟩:=mid
  have dv:h∣B.derivative+g^2*(f^2*hasseDeriv 2 h):=by
    obtain ⟨a,e⟩:=j.aligned
    unfold J51 at e
    refine ⟨g^2*a-(D51 h f g)^2-g^2*(h*Hxx51 h+f*dXBi h.derivative),?_⟩
    linear_combination e
  rw[hy] at dv
  let p:=g^2*(f^2*C b)
  have dp:p.natDegree≤10:=by
    calc
     _≤(g^2).natDegree+(f^2*C b).natDegree:=natDegree_mul_le
     _≤2*g.natDegree+(2*f.natDegree+(C b).natDegree):=by
       rw[natDegree_pow]
       exact Nat.add_le_add_left (natDegree_mul_le.trans (by rw[natDegree_pow])) _
     _≤10:=by rw[ad,natDegree_C];omega
  let z:=B.derivative+p
  have zd:z.natDegree≤12:=by
    exact natDegree_add_le _ _ |>.trans (max_le ((natDegree_derivative_le B).trans (by omega)) (by omega))
  have d:h.coeff 4∣z.coeff 12:=by
   rcases lt_or_eq_of_le zd with less|eq
   ·rw[coeff_eq_zero_of_natDegree_lt less];exact dvd_zero _
   change h∣z at dv
   rw[←hd,←eq]
   change h.leadingCoeff∣z.leadingCoeff
   obtain ⟨q,hq⟩:=dv
   rw[hq,leadingCoeff_mul];exact dvd_mul_right _ _
  have one:(↑(13:ℕ):L[X])=1:=by rw[CharTwo.natCast_eq_mod];norm_num
  unfold z at d
  rw[coeff_add,coeff_eq_zero_of_natDegree_lt (dp.trans_lt (by decide:10<12)),add_zero,
    coeff_derivative,←Nat.cast_succ,show Nat.succ 12=13 from rfl,one,mul_one] at d
  exact d
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
open Projective47
theorem leadingDiv60 {A a:BiPoly K} {V:Finset RatK}
  (t:Survey D T ix b dL (a.map μ) (A.map μ)) (f:Twin s)
  (recov:Recovered d D.f1 D.f0 A a 1300 V) (he:t.tier.e=13):
  μ (D.gj 2)∣(A.map μ).coeff 13:=by
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have ad:a.natDegree=0:=(natDegree_map_eq_of_injective mi a).symm.trans t.tier.gd
  have bd:A.natDegree≤13:=(natDegree_map_eq_of_injective mi A).symm.trans_le (t.tier.bd.trans he.le)
  have fd:D.f0.natDegree≤5:=(natDegree_map_eq_of_injective mi D.f0).symm.trans_le t.ct.fc
  have h:=topDiv60 recov.jet D.f1_natDegree_eq fd bd ad (hmid44 f)
  rw[show D.f1.coeff 4=D.gj 2 from D.f1_coeff_even 2] at h
  rw[coeff_map]
  exact map_dvd μ h
include NL in
theorem farPoint60 (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (x:L) (off:¬∃i,point i=x) (tx:(μ T).eval x≠0)
  (vx:(μ (D.gj 2)).eval x=0)
  (pr:(chart W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0):
  t.excess60 (some x)≤ -1:=by
  have tok:token D (some x)=0:=by rw[token,off_marks D off]
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,wage,off_marksLow D T off,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.f1_coeff_even 2]
  have qu (i:↥t.labels):(dn t.Q (some x) i).eval 0≠0:=by
   obtain ⟨R,dv,_,_,cop⟩:=t.clean i
   have rn: R.eval x≠0:=by
    refine (pair_good cop x).resolve_right ?_
    rw[hh,eval_mul,vx,zero_mul];simp
   rw[dn,uni,taylor_eval,zero_add]
   intro e
   have w:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
   rw[eval_mul] at w
   exact mul_ne_zero rn tx w
  have low:((chart W₀ H₀ h₀ (some x)).coeff 4).eval 0=0:=by
    rw[Push.chart,coeff_map,hh]
    change (taylor x _).eval 0=0
    rw[taylor_eval,zero_add];exact vx
  have top:((chart W₀ t.tier.J A (some x)).coeff t.tier.e).eval 0=0:=by
    rw[Push.chart,coeff_map,he]
    change (taylor x _).eval 0=0
    rw[taylor_eval,zero_add];exact eval_eq_zero_of_dvd_of_eval_eq_zero div vx
  have pay:=t.frame.far60 n t.tier.low t.tier.high (some x)
   (by
    intro i
    have w:=t.raw NL (some x) i
    rw[show tord (μ T) (some x)=0 from rootMultiplicity_eq_zero tx,mul_zero,pow_zero,one_mul] at w
    exact w) qu low top pr p px
  unfold excess60
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tok,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[metric,px] at pay
  exact pay
