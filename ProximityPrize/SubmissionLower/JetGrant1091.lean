import ProximityPrize.SubmissionLower.JetFund
import ProximityPrize.SubmissionLower.JetVanish
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.Reserve107
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false

namespace Aster71.Bevel
open Finset
def Stipend.tallMet{ι:Type} [Fintype ι](T:Stipend)(L h:ℕ)(μ:ι→ℕ):=
 ∀M,T.floorAt M≤(∑i,Vault.work M (μ i))+Vault.level M L+T.depthAt M*(1091-h)

end Aster71.Bevel
namespace Aster71.Step14
open Bevel Swell
def Info.tallCommon(k:Info)(M:ℕ):=
 if 23≤M then (if k.gap=1 then 2*Vault.pairOrder M*178305-132162 else 0)
 else if k.gap=1 then M*178305 else 0

def Info.tallSummit(k:Info)(g M:ℕ):=
 if k.parity=1 then
  if k.b=7∧g=3∧M=5 then 1052296 else if M=8 then 1577224 else if M=10 then 1843728 else 0
 else if k.parity=2 then
  if M=7 then 1441781 else if M=9 then 1707206 else 0
 else 0

def Info.tallSlope(k:Info)(g M:ℕ):=
 if 7≤k.b∧k.b≤14∧4≤g∧k.b-3=M then 262144+(k.b-1)*132052 else 0

def Info.tallDepth(k:Info)(M:ℕ):=
 if M=17∨M=16∨M=15 then 22 else
 if k.family=1∧k.parity=1∧M=10 then 8 else
 if k.family=1∧k.parity=2∧M=10 then 6 else
 if k.family=1∧k.parity=1∧M=8 then 4 else
 if k.family=1∧k.parity=2∧M=9 then 3 else 0

def Info.tallFund(k:Info)(g:ℕ):Stipend:=
 ⟨fun M=>
  if 23≤M then k.tallCommon M else
  if M=17 then (if k.family=1∧k.parity=1∧k.b≤13 then 1887000 else 0) else
  if M=16 then (if k.family=1∧k.parity=2∧k.b≤13∧k.r=3 then 1805200 else 0) else
  if M=15 then (if k.family=1∧k.parity=2∧k.b≤13∧(k.b+g≤16∨k.b≤12) then 1804200 else 0) else
  if 18≤M then 0 else
  max (k.tallCommon M) (if k.family=2 then
   (if k.u=7∧k.b≤13∧M=10 then 1754889 else 0) else if k.family=1 then
   max (k.linear M) (max (k.tallSummit g M) (k.tallSlope g M)) else k.crest g M),
  k.tallDepth⟩

end Aster71.Step14
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
structure JetTraceCore(ρ:K →+* k) (fam:Family) (D:Polynomial k) (S:Axis k):Prop where
 positive:0<D.natDegree
 tight:D.natDegree≤1059
 splits:D.Splits
 fits:Contact.Fits fam (131071+D.natDegree)
 sites:∀i,IsCoprime D (localX (grid ρ i))
 clean:IsCoprime D S.determinant
 residue:∀z∈fam.labels,S.residue D (ρ z) ((fam.g z).map ρ)

namespace JetTraceCore
variable(τ:JetTraceCore ρ fam D S)
include τ

theorem short:D.natDegree≤1059:=τ.tight.trans (by decide)
theorem wide:D.natDegree≤1059:=τ.short.trans (by decide)
theorem nonzero:D≠0:=fun he=>τ.positive.ne' (by rw[he,Polynomial.natDegree_zero])

theorem toTrace: JetTrace ρ fam D S:= by
  have hd:= τ.tight
  have hn:= τ.nonzero
  have ht: D.natDegree + D.roots.toFinset.card≤ 2118:= by
    rw[←Jet.reduced_degree]
    have he:= Polynomial.natDegree_le_of_dvd (Jet.reduced_dvd hn τ.splits) hn
    omega
  exact { positive:= τ.positive, tight:= hd.trans (by decide), toll:= ht, splits:= τ.splits,
          fits:= τ.fits, sites:= τ.sites, clean:= τ.clean, residue:= τ.residue }

end JetTraceCore

theorem JetTrace.toCore(τ:JetTrace ρ fam D S)(hd:D.natDegree≤1059):
  JetTraceCore ρ fam D S:=
 ⟨τ.positive,hd,τ.splits,τ.fits,τ.sites,τ.clean,τ.residue⟩

end Aster71.Swell
end
set_option maxRecDepth 34000
set_option maxHeartbeats 4000000

noncomputable section
namespace Aster71.Odd
section
set_option autoImplicit false
set_option linter.all false
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 34000
def Rate.addHeight(w: Rate)(R h: ℕ): Rate:=
  { w with one:= fun i=>w.one i + w.tax*h*i,
           many:= fun j i=>w.many j i + w.tax*h*i,
           cash:= w.cash + w.tax*h*R }

theorem Paid.addHeight{w:Rate}{R A D:ℕ}(hp:Paid w R A D)(h:ℕ):
  Paid (w.addHeight R h) R A (D+h):=by
 refine⟨hp.cap,hp.content,?_,?_,?_,?_⟩
 · intro n hn
   obtain⟨u,hu⟩:=hp.test n hn
   refine⟨u,?_⟩
   rw[Row.test,Bool.and_eq_true,decide_eq_true_eq] at hu ⊢
   refine⟨⟨hu.1.1,?_⟩,hu.2⟩
   change 262144*u.base+u.strike*((D+h)*n*(n+1))+u.mark*(262144-A+(D+h)) ≤
    w.one (n+1)+w.tax*h*(n+1)
   have hs:u.strike*n+u.mark≤w.tax:=
    (Nat.add_le_add_right (Nat.mul_le_mul_left u.strike (by omega:n≤2*n+1)) _).trans hu.1.1
   have ht:=Nat.mul_le_mul_right (h*(n+1)) hs
   have he:=Nat.zero_le (u.mark*h*n)
   have hb:=hu.1.2
   linear_combination hb+ht+he
 · intro j i t hj hi hR hf
   simp only[Rate.addHeight]
   have:=hp.step j i t hj hi hR hf
   rw[mul_add _ i t]
   omega
 · intro j i hj hi
   simp only[Rate.addHeight]
   have hb:=hp.final j i hj hi
   have he:=congrArg (fun x=>w.tax*h*x) (Nat.add_sub_of_le hi)
   linear_combination hb+he
 · intro i t hi ht
   simp only[Rate.addHeight]
   have hb:=hp.pair i t hi ht
   have he:=congrArg (fun x=>w.tax*h*x) (Nat.add_sub_of_le ht)
   linear_combination hb+he

end
section
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k][CharP k 2130706433]{d n:ℕ}{F:k[X][X]}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem jetCollect3(g:Samples pin msg d 178305)(hd:d≤132130)(hf:F≠0)
  (hr:F.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-C (pin i))^(due3 (μ i) j)∣(taylor (C (msg i)) F).coeff j)
  (hm:height d F+d*3≤n):
  1887000≤(∑i,(10-μ i))+(n+(632*(n-1558000)+999)/1000)+22*(132130-d):=by
 have hb:=barrier g hd (rate3Paid.addHeight 79) hf hr (show Covers due3 (rate3.addHeight 10 79) 100000 10 889600 from cover3) hv hm
 change 233203302400+163200*(d*(10+3))≤221864194240+163200*n+100000*∑i,(10-μ i) at hb
 omega

theorem jetCollect4(g:Samples pin msg d 178305)(hd:d≤132130)(hf:F≠0)
  (hr:F.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-C (pin i))^(due4 (μ i) j)∣(taylor (C (msg i)) F).coeff j)
  (hm:height d F+d*4≤n):
  1887000≤(∑i,(10-μ i))+(n+(632*(n-1558000)+999)/1000)+22*(132130-d):=by
 have hb:=barrier g hd (rateEightPaid.addHeight 79) hf hr (show Covers due4 (rateEight.addHeight 8 79) 100000 10 789600 from coverEight) hv hm
 change 206988902400+163200*(d*(8+4))≤178519115588+163200*n+100000*∑i,(10-μ i) at hb
 omega

end
end Aster71.Odd
end
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
section
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}
open Contact.Triple.LineEight
theorem JetTraceCore.collectWide(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=6)
  (hbase:QBase H F b)(hn:F≠0)(M κ n:ℕ)(hn₁:n≤M-κ)

  (drop:∀i,lineX (grid ρ i)^(min (μ i) M-κ)∣tube (grid ρ i) (word ρ fam i) F)
  (extra:∀i, ∀j≤10,lineX (grid ρ i)^(min (μ i) M-κ-n)∣tube (grid ρ i) (word ρ fam i) (iter 0 j F)):
  (M-κ)*178305+(M-κ-n)*83839+b*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 obtain⟨hdn,hw⟩:=full_box.mp hbase.mem
 have hb:F.totalDegree ≤251:=by omega
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.mid_high.not_ge (mid_regular_section hh table.toMidSetup
   (full_box.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz))
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz
 have hdeg:=hbase.cost ((fam.g z).map ρ) (131071+D.natDegree) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
 let val:=fun i=>min (μ i) M-κ
 let v:=fun i=>if i∈J then val i else val i-n
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>exact read_order (hs i hi) (drop i)
  have hdiv:lineX (grid ρ i)^(val i-n)∣F:=by
   refine lift_dvd (β:=word ρ fam i) hw hdn (by omega) ?_
   intro j hj
   exact extra i j hj
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans (Nat.le_refl _)
 have hsum:(M-κ)*178305+(M-κ-n)*83839≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hi:(∑_:I,(M-κ-n))=(M-κ-n)*262144:=by simp[IRSProfile.card_index,mul_comm]
  have hj:(∑i:I,if i∈J then min (M-κ) n else (0:ℕ))=min (M-κ) n *178305:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[show(M-κ)*178305+(M-κ-n)*83839=(M-κ-n)*262144+min (M-κ) n*178305 by omega,
   ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v val;split<;>omega)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _

theorem JetTraceCore.oddSamples(τ:JetTraceCore ρ fam D S):
  Odd.Samples (grid ρ) (word ρ fam) (131071+D.natDegree) 178305:=by
 refine⟨IRSProfile.card_index,?_,?_⟩
 · intro U V hv
   obtain⟨z,hz,y,hy,hzy⟩:=fam.pair
   have hex:∃a∈fam.labels,U+V*((fam.g a).map ρ)≠0:=by
    by_contra! he
    have hp:=add_left_cancel ((he z hz).trans (he y hy).symm)
    exact fam.distinct hz hy hzy (Polynomial.map_injective ρ ρ.injective (mul_left_cancel₀ hv hp))
   obtain⟨a,ha,hne⟩:=hex
   obtain⟨J,hJ,hits⟩:=chosen ρ fam ha
   exact⟨_,J,(Polynomial.natDegree_map_le ..).trans (τ.fits _ ha),hJ,hits,hne⟩
 intro P m hn hd
 exact roots_bound (J:=univ) (μ:=m) (grid_inj ρ) hn (fun i _=>hd i)

theorem JetTraceCore.evenTen(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=0):
  1843472≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H+8*(1059-D.natDegree):=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho

 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have short:=τ.short
 have pos:=τ.positive
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hl:v.degree≤12:=by omega
 have h₃:v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 by_cases hlarge:8≤v.degree
 · have hr:=even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
    (131071+D.natDegree) ((14-v.degree)/2) (by omega) (even10 hp hu ht v hq h₃ hl ho)
   interval_cases v.degree<;>omega
 by_cases hex:∃w∈H.support,ord w=6∧w.degree=v.degree∧0<w 0
 · obtain⟨w,hw,hwq,hwdeg,hw₀⟩:=hex
   have hn:=cut_ne hw (by omega)
   have hw₃:w 3≤1:=by
    rw[←Clipped.tag_eq]
    exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hw).trans ht
   let x:=w-Finsupp.single (0:Fin 4) 1
   have hx:x 0+1=w 0∧x 1=w 1∧x 2=w 2∧x 3=w 3:=by
    simp[x,Finsupp.single_apply];omega
   have hd':x.degree+1=w.degree:=by rw[deg_eq,deg_eq];omega
   have hi:ord x=6:=by rw[ord_eq] at hwq ⊢;omega
   have hdiff:pd 0 (cut x H)=cut w H:=by
    unfold cut
    rw[←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
   have hn':cut x H≠0:=fun hz=>hn (by rw[←hdiff,hz,map_zero])
   have hs:=cut_affine hi (fun y hy he=>(hm y hy he).trans (by omega)) hu
   have drop:=low10 hp hu ht x hi (by omega) (by omega) (by omega)
   have hr:=τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(15-x.degree)/2) 1
    (by omega) drop (fun i j _=>beyond hs (drop i) j)
   have up:x.degree≤5:=by omega
   interval_cases x.degree<;>omega
 have hpure:∀y∈H.support,ord y=6→v.degree≤y.degree→y 0=0:=by
  intro y hy he hy'
  by_contra hne
  exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
 have hv0:=hpure v hv hq le_rfl
 have hr:=even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
  (131071+D.natDegree) ((16-v.degree)/2) (by omega) (pure_drop hp hu ht v hq h₃ (by omega) ho hv0 hpure)
 interval_cases v.degree<;>omega

private theorem jetEvenAffine{p n h t:ℕ}(hl:5≤t)(hu:t≤11)(ho:t%2=1)
  (hr:(10-(10-(15-t)/2))*178305+(10-(10-(15-t)/2)-1)*83839+
   t*(131071+h)≤p+n):
  1887000≤p+(n+(632*(n-1558000)+999)/1000)+22*(1059-h):=by
 have hf:1887000≤p+n+22*(1059-h):=by interval_cases t<;>omega
 exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)

private theorem jetEvenFlat{p n h t:ℕ}(hu:t≤6)(ho:t%2=0)
  (hr:(16-t)/2*262144+t*(131071+h)≤p+n):
  1887000≤p+(n+(632*(n-1558000)+999)/1000)+22*(1059-h):=by
 have hf:1887000≤p+n+22*(1059-h):=by interval_cases t<;>omega
 exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)

theorem JetTraceCore.evenBoost(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=0)(hD:D.natDegree≤1059):
  let level17:ℕ:=altitude (131071+D.natDegree) H
  1887000≤(∑i,(10-μ i))+(level17+(632*(level17-1558000)+999)/1000) +
   22*(1059-D.natDegree):=by
 intro level17
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1887000≤(∑i,(10-μ i))+(level17+(632*(level17-1558000)+999)/1000) +
    22*(1059-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.jetCollect3 τ.oddSamples (by omega) hn' hr
   (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  rw[show 22*(132130-(131071+D.natDegree))=22*(1059-D.natDegree) by omega] at hc
  exact hc
 have via4 (x:Shape) (hx:ord x=6) (hl:x.degree=4) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤8+x.degree)
   (hv:∀i j,j≤8→lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1887000≤(∑i,(10-μ i))+(level17+(632*(level17-1558000)+999)/1000) +
    22*(1059-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.jetCollect4 τ.oddSamples (by omega) hn' hr
   (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  rw[show 22*(132130-(131071+D.natDegree))=22*(1059-D.natDegree) by omega] at hc
  exact hc
 by_cases h222:(pd 2 (pd 2 (pd 2 H)))=0
 swap
 · refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h222
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard222 _ _ hu.le hz (hp i).divides j hj
 by_cases h123:(pd 1 (pd 2 (pd 3 H)))=0
 swap
 · refine via3 (axis22 1 1 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h123
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard123 _ _ hu.le hz (hp i).divides j hj
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho

 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hl:v.degree≤12:=by omega
 have hh₀:summit H≤12:=by rw[hs₁];exact hl
 by_cases h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0
 swap
 · refine via4 (axis22 3 0 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1113
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact evenGuard1113 _ _ hu.le hz h222 h123 (hp i).divides j hj
 by_cases h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0
 swap
 · refine via4 (axis22 2 2 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1122
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact evenGuard1122 _ _ hu.le hz h222 h123 (hp i).divides j hj
 have h₃:v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 by_cases hex:∃w∈H.support,ord w=6∧w.degree=v.degree∧0<w 0
 · obtain⟨w,hw,hwq,hwdeg,hw₀⟩:=hex
   have hn:=cut_ne hw (by omega)
   have hw₃:w 3≤1:=by
    rw[←Clipped.tag_eq]
    exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hw).trans ht
   let x:=w-Finsupp.single (0:Fin 4) 1
   have hx:x 0+1=w 0∧x 1=w 1∧x 2=w 2∧x 3=w 3:=by
    simp[x,Finsupp.single_apply];omega
   have hd':x.degree+1=w.degree:=by rw[deg_eq,deg_eq];omega
   have hi:ord x=6:=by rw[ord_eq] at hwq ⊢;omega
   have hdiff:pd 0 (cut x H)=cut w H:=by
    unfold cut
    rw[←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
   have hn':cut x H≠0:=fun hz=>hn (by rw[←hdiff,hz,map_zero])
   have hs:=cut_affine hi (fun y hy he=>(hm y hy he).trans (by omega)) hu
   have hlo:5≤x.degree:=by
    by_contra! hhx
    have hodd:x.degree%2=1:=by omega
    rw[deg_eq] at hhx hodd
    rw[ord_eq] at hi
    have hvx:(x 1=0∧x 2=3∧x 3=0)∨(x 1=1∧x 2=1∧x 3=1):=by omega
    apply hn'
    unfold cut
    rcases hvx with ⟨a,b,c⟩|⟨a,b,c⟩
    · rw[a,b,c]
      change iter 0 _ (pd 2 (pd 2 (pd 2 H)))=0
      rw[h222]
      exact axisNil _
    rw[a,b,c]
    change iter 0 _ (pd 1 (pd 2 (pd 3 H)))=0
    rw[h123]
    exact axisNil _
   have drop:=drop22 hp hu ht h222 h123 h1113 h1122 x hi (by omega) (by omega) (by omega) hn'
   have hr:=τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(15-x.degree)/2) 1
    (by omega) drop (fun i j _=>beyond hs (drop i) j)
   exact jetEvenAffine (t:=x.degree) hlo (by omega) (by omega) hr
 have hpure:∀y∈H.support,ord y=6→v.degree≤y.degree→y 0=0:=by
  intro y hy he hy'
  by_contra hne
  exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
 have hv0:=hpure v hv hq le_rfl
 have hsmall:v.degree≤6:=by rw[deg_eq];rw[ord_eq] at hq;omega
 have hr:=even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
  (131071+D.natDegree) ((16-v.degree)/2) (by omega) (pure_drop hp hu ht v hq h₃ hsmall ho hv0 hpure)
 exact jetEvenFlat hsmall ho hr

theorem JetTraceCore.oddSixteen(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hpair:Bevel.topPair H=3)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=1)(hD:D.natDegree≤1059):
  let level16:ℕ:=altitude (131071+D.natDegree) H
  1805200≤(∑i,(10-μ i))+(level16+(level16-1787000+1)/2) +
   22*(1059-D.natDegree):=by
 intro level16
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1805200≤(∑i,(10-μ i))+(level16+(level16-1787000+1)/2) +
    22*(1059-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.viaOdd3 (H:=1059) (h:=D.natDegree) τ.oddSamples (by decide) hD
   hn' hr (μ:=μ)
   (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact hc
 have h222:=three22 hu hpair hb
 refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
 · rw[axisCut]
   exact h222
 · intro y hy he
   rw[axisDegree]
   exact(le_totalDegree hy).trans hb
 intro i j hj
 rw[axisCut]
 exact guard222 _ _ hu.le hz (hp i).divides j hj

theorem JetTraceCore.oddFifteen(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=1)(hs:topSlope H≤16∨H.totalDegree≤12)(hD:D.natDegree≤1059):
  let level15:ℕ:=altitude (131071+D.natDegree) H
  1804200≤(∑i,(10-μ i))+(level15+(level15-1782000+2)/3) +
   22*(1059-D.natDegree):=by
 intro level15
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1804200≤(∑i,(10-μ i))+(level15+(level15-1782000+2)/3) +
    22*(1059-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.viaOdd3 (H:=1059) (h:=D.natDegree) τ.oddSamples (by decide) hD
   hn' hr (μ:=μ)
   (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact Odd.lower15 (n:=level15) (w:=1059-D.natDegree) hc
 have via4 (x:Shape) (hx:ord x=6) (hl:x.degree=4) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤7+x.degree)
   (hv:∀i j,j≤7→lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1804200≤(∑i,(10-μ i))+(level15+(level15-1782000+2)/3) +
    22*(1059-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.viaOdd4 (H:=1059) (h:=D.natDegree) τ.oddSamples (by decide) hD
   hn' hr (μ:=μ)
   (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact hc
 by_cases h222:(pd 2 (pd 2 (pd 2 H)))=0
 swap
 · refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h222
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard222 _ _ hu.le hz (hp i).divides j hj
 by_cases h123:(pd 1 (pd 2 (pd 3 H)))=0
 swap
 · refine via3 (axis22 1 1 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h123
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard123 _ _ hu.le hz (hp i).divides j hj
 have hh₀:=tight22 hu ht hs hb h222 h123 ho
 by_cases h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0
 swap
 · refine via4 (axis22 3 0 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1113
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact guard1113 _ _ hu.le hz h222 h123 (hp i).divides j hj
 by_cases h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0
 swap
 · refine via4 (axis22 2 2 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1122
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact guard1122 _ _ hu.le hz h222 h123 (hp i).divides j hj
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho

 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hc:=small22 (d:=131071+D.natDegree) (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
  h222 h123 h1113 h1122 v hq hv (by omega) ho hm
 change 1831168≤(∑i,(10-μ i))+level15 at hc
 omega

theorem JetTraceCore.collectWide7(τ:JetTraceCore ρ fam D S)(g:Nonempty (MidConcrete k fam jets))
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=7)
  (hbase:QBase7 H F b)(hn:F≠0)(M κ n:ℕ)(hn₁:n≤M-κ)

  (drop:∀i,lineX (grid ρ i)^(min (μ i) M-κ)∣tube (grid ρ i) (word ρ fam i) F)
  (extra:∀i, ∀j≤10,lineX (grid ρ i)^(min (μ i) M-κ-n)∣tube (grid ρ i) (word ρ fam i) (iter 0 j F)):
  (M-κ)*178305+(M-κ-n)*83839+b*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 obtain⟨hdn,hw⟩:=full_box.mp hbase.mem
 have hb:F.totalDegree ≤251:=by omega
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.mid_high.not_ge (mid_regular_section hh table.toMidSetup
   (full_box.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz))
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz
 have hdeg:=hbase.cost ((fam.g z).map ρ) (131071+D.natDegree) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
 let val:=fun i=>min (μ i) M-κ
 let v:=fun i=>if i∈J then val i else val i-n
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>exact read_order (hs i hi) (drop i)
  have hdiv:lineX (grid ρ i)^(val i-n)∣F:=by
   refine lift_dvd (β:=word ρ fam i) hw hdn (by omega) ?_
   intro j hj
   exact extra i j hj
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans (Nat.le_refl _)
 have hsum:(M-κ)*178305+(M-κ-n)*83839≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hi:(∑_:I,(M-κ-n))=(M-κ-n)*262144:=by simp[IRSProfile.card_index,mul_comm]
  have hj:(∑i:I,if i∈J then min (M-κ) n else (0:ℕ))=min (M-κ) n *178305:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[show(M-κ)*178305+(M-κ-n)*83839=(M-κ-n)*262144+min (M-κ) n*178305 by omega,
   ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v val;split<;>omega)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _


open Contact.Triple.SevenTen

private theorem jetOrdinaryNumber(q n:ℕ)(hq:620<q)(hl:3≤n)(hn:n≤12)
  (he:n%2=0∨n≤7):
  let κ:=10-max (10-n) ((15-n)/2)
  1754889≤(10-κ)*178305+(10-κ-1)*83839+n*(131071+q):=by
 intro κ
 unfold κ
 interval_cases n<;>omega

theorem JetTraceCore.tenOrdinary(τ:JetTraceCore ρ fam D S)(g:Nonempty (MidConcrete k fam jets))
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=7)
  (hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hD:620<D.natDegree):
  1754889≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H:=by
 have pay (x:Shape) (hx:ord x=7) (hl:x.degree≤12) (ht:x.degree%2=0∨x 0=0)
   (hm:∀y∈H.support,ord y=7→y.degree≤x.degree+1)
   (hn:cut x H≠0)
   (h6:x.degree=7→ ∀(a b c d:ℕ),a+b+c+d=6→ b+2*c+3*d=7 →
    iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0):
   1754889≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H:=by
  have hs:=cut_affine7 hx hm hu
  have drop (i:I):=tenDrop _ _ hu.le hx hl ht h6 (hp i).divides
  have hr:=τ.collectWide7 g hh hu (affineCost7 hn hs) hn 10
   (10-max (10-x.degree) ((15-x.degree)/2)) 1
   (by omega) drop (fun i j _=>beyond7 hs (drop i) j)
  refine(jetOrdinaryNumber _ _ hD ?_ hl ?_).trans hr
  · rw[deg_eq]
    rw[ord_eq] at hx
    omega
  · rw[deg_eq] at ht ⊢
    rw[ord_eq] at hx
    omega
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun y=>ord y=7).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun y=>y.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hm (y:Shape) (hy:y∈H.support) (he:ord y=7):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hn':=cut_ne hv (by omega)
 by_cases hpar:v.degree%2=0
 · exact pay v hq (by omega) (Or.inl hpar)
    (fun y hy hz=>Nat.le_succ_of_le (hm y hy hz)) hn' (by intro;omega)
 by_cases h₀:0<v 0
 · let w:=v-Finsupp.single (0:Fin 4) 1
   have hw:w 0+1=v 0∧w 1=v 1∧w 2=v 2∧w 3=v 3:=by
    simp[w,Finsupp.single_apply];omega
   have hd':w.degree+1=v.degree:=by rw[deg_eq,deg_eq];omega
   have hi:ord w=7:=by rw[ord_eq] at hq ⊢;omega
   have hdiff:pd 0 (cut w H)=cut v H:=by
    unfold cut
    rw[←iter_more,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]
   have hn'':cut w H≠0:=fun hz=>hn' (by rw[←hdiff,hz,map_zero])
   exact pay w hi (by omega) (Or.inl (by omega))
    (fun y hy hz=>(hm y hy hz).trans hd'.ge) hn'' (by intro;omega)
 have hsmall:v.degree≤7:=by rw[ord_eq] at hq;rw[deg_eq];omega
 by_cases h6:∃y:Shape,ord y=7∧y.degree=6∧cut y H≠0
 · obtain⟨y,hy,hd,hn⟩:=h6
   exact pay y hy (by omega) (Or.inl (by omega))
    (fun z hz ho=>(hm z hz ho).trans (by omega)) hn (by intro;omega)
 refine pay v hq (by omega) (Or.inr (by omega))
  (fun y hy hz=>Nat.le_succ_of_le (hm y hy hz)) hn' ?_
 intro _ a b c d hdeg hord
 by_contra hne
 let y:Shape:=Finsupp.equivFunOnFinite.symm ![a,b,c,d]
 have hy:ord y=7:=by rw[ord_eq];exact hord
 have hdy:y.degree=6:=by rw[deg_eq];exact hdeg
 exact h6 ⟨y,hy,hdy,hne⟩

end
section
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
theorem JetTraceCore.twice_floor14(τ:JetTraceCore ρ fam D S)(q:ℕ)
  (hs:twoSpare14 ρ fam E H)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  2*q*178305-132130≤(∑i,((q-μ i)+(q-1-μ i))) +
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) H):=by
 unfold twoSpare14 at hs
 obtain⟨z,hz,z',hz',hne⟩:=Finset.one_lt_card.mp hs
 obtain⟨hz,hn⟩:=mem_filter.mp hz
 obtain⟨hz',hn'⟩:=mem_filter.mp hz'
 obtain⟨J,hc,hJ⟩:=chosen ρ fam hz
 obtain⟨V,hc',hV⟩:=chosen ρ fam hz'
 have hf (z:K) (hz:z∈fam.labels):
   ((fam.g z).map ρ).natDegree≤131071+D.natDegree:=
  (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hpair:(J ∩ V).card≤132130:=by
  have hne':(fam.g z).map ρ≠(fam.g z').map ρ:=
   fun he=>fam.distinct hz hz' hne ((Polynomial.map_injective _ ρ.injective) he)
  have hx:(J ∩ V).card≤((fam.g z).map ρ-(fam.g z').map ρ).natDegree:=by
   apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (sub_ne_zero.mpr hne') (grid_inj ρ).injOn
   intro i hi
   rw[Polynomial.eval_sub,hJ i (mem_inter.mp hi).1,hV i (mem_inter.mp hi).2,sub_self]
  have hd:=hx.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (hf z hz) (hf z' hz')))
  have:=τ.tight
  omega
 have short (w:K) (hw:w∈fam.labels)
   (hnw:eval (jets w) (toE H)≠0)
   (A:Finset I)(ha:A.card=178305)
   (hsw:∀i∈A,((fam.g w).map ρ).eval (grid ρ i)=word ρ fam i):
   q*178305≤(∑i∈A,(q-μ i))+altitude (131071+D.natDegree) H:=by
  have hn:eval (state ((fam.g w).map ρ)) H≠0:=fun he=>hnw (read_zero.mpr he)
  have hr:=(roots_bound (J:=A) (μ:=μ) (grid_inj ρ) hn
   (fun i h=>read_order (hsw i h) (hp i).divides)).trans (read_degree (hf w hw) H)
  have h:=sum_shortfall A μ 1 q
  simp only[ha,one_mul] at h
  exact h.trans (Nat.add_le_add_left hr _)
 have h₁:=short z hz hn J hc hJ
 have h₂:=short z' hz' hn' V hc' hV
 have hU:(∑i∈J ∪ V,(q-μ i))≤ ∑i,(q-μ i):=
  sum_le_univ_sum_of_nonneg (fun i=>Nat.zero_le _)
 have hI:(∑i∈J ∩ V,(q-μ i))≤(∑i,(q-1-μ i))+132130:=by
  refine le_trans (show(∑i∈J ∩ V,(q-μ i)) ≤
   ∑i∈J ∩ V,((q-1-μ i)+1) from sum_le_sum fun _ _=>by omega) ?_
  rw[sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  exact Nat.add_le_add (sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)) hpair
 have hu:=Finset.sum_union_inter (f:=fun i=>q-μ i) (s₁:=J) (s₂:=V)
 rw[sum_add_distrib]
 clear * - h₁ h₂ hU hI hu
 omega

theorem JetTraceCore.grant(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hf:MidMeans ρ fam E H f)
  (hd:980<D.natDegree)(hb:f.b=H.totalDegree)(hu:f.u=Raw.index H)
  (hs:topSlope H=f.b+j)
  (hD:f.family=2→ Clipped.endWeight H=2)
  (hpair:f.family=2→Bevel.topPair H=f.r)
  (hpairL:f.family=1→Bevel.topPair H=f.r)
  (hL:f.family=1→Raw.index H=6∧Clipped.endWeight H≤1)
  (hcre:f.family=0→3≤f.parity →
   ∃y∈H.support,Finsupp.weight Aster71.Bevel.slope y=topSlope H∧y.degree=f.parity)
  (hE:f.parity=1→f.b≤13∧summit H%2=0)
  (hO:f.parity=2→f.b≤13∧summit H%2=1)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (f.jetFund j).jetMet (altitude (131071+D.natDegree) H) D.natDegree μ:=by

 intro M
 by_cases h23:23≤M
 · simp only[Info.jetFund,Info.jetCommon,Vault.work,Vault.level,if_pos h23]
   split
   next hc=>
    exact(τ.twice_floor14 (Vault.pairOrder M) (hf.spare hc) hp).trans (Nat.le_add_right ..)
   exact Nat.zero_le _
 by_cases hother:M=22∨M=21∨M=20∨M=19∨M=18
 · have hskip:18≤M:=by omega
   have h17:M≠17:=by omega
   have h16:M≠16:=by omega
   have h15:M≠15:=by omega
   simp only[Info.jetFund,if_neg h23,if_neg h17,if_neg h16,if_neg h15,if_pos hskip]
   exact Nat.zero_le _
 have h22:M≠22:=by omega
 have h21:M≠21:=by omega
 have h20:M≠20:=by omega
 have h19:M≠19:=by omega
 have h18:M≠18:=by omega
 by_cases h17:M=17
 · simp only[Info.jetFund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_pos h17]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hE hc.2.1
    rw[show f.jetDepth 17=22 from by simp[Info.jetDepth]]
    exact τ.evenBoost g hh hi ht (by omega) hp hv τ.tight
   exact Nat.zero_le _
 by_cases h16:M=16
 · simp only[Info.jetFund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_pos h16]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    have hq:Bevel.topPair H=3:=(hpairL hc.1).trans hc.2.2.2
    rw[show f.jetDepth 16=22 from by simp[Info.jetDepth]]
    exact τ.oddSixteen g hh hi ht hq (by omega) hp hv τ.tight
   exact Nat.zero_le _
 by_cases h15:M=15
 · simp only[Info.jetFund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_pos h15]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    rw[show f.jetDepth 15=22 from by simp[Info.jetDepth]]
    exact τ.oddFifteen g hh hi ht (by omega) hp hv (by omega) τ.tight
   exact Nat.zero_le _
 have hskip:¬18≤M:=by omega
 simp only[Info.jetFund,max_le_iff,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_neg h15,if_neg h18,if_neg hskip]
 have h₀:131071≤131071+D.natDegree:=Nat.le_add_right ..
 constructor
 · apply le_trans _ (Nat.le_add_right ..)
   unfold Info.jetCommon
   rw[if_neg h23]
   split
   next hv=>
    have ht:=hf.spare hv
    unfold twoSpare14 at ht
    obtain⟨z,hm,_,_,_⟩:=Finset.one_lt_card.mp ht
    obtain⟨hz,hz'⟩:=mem_filter.mp hm
    obtain⟨J,hc,hs'⟩:=chosen ρ fam hz
    exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
     hs' hc hp (fun he=>hz' (read_zero.mpr he)) M
   exact Nat.zero_le _
 split
 next h₂=>
  split
  next hc=>
   have hm:M=10:=hc.2.2
   subst M
   exact(τ.tenOrdinary g.table hh (by omega) (by omega) hp (by omega)).trans (Nat.le_add_right ..)
  exact Nat.zero_le _
 split
 next h₁=>
  obtain⟨hi,ht⟩:=hL h₁
  rw[max_le_iff,max_le_iff]
  refine⟨?_,?_,?_⟩
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Info.linear
    split_ifs with hl he he' he''
    · subst M
      exact reserve7 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · subst M
      exact reserve8 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · subst M
      exact reserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · exact Nat.zero_le _
    exact Nat.zero_le _
  · unfold Info.jetSummit
    split
    next he=>
     obtain⟨hl,hv⟩:=hE he
     split
     next h5=>
      have:M=5:=h5.2.2
      subst M
      exact(slope_five_peak (grid_inj ρ) IRSProfile.card_index hp (by omega) hi
       (by omega) (131071+D.natDegree) (by omega)).trans (Nat.le_add_right ..)
     split_ifs with ha ha'
     · subst M
       have hv':=plusReserve8' (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv τ.positive
       rw[show f.jetDepth 8=4 from by simp[Info.jetDepth,h₁,he]]
       apply le_trans _ (Nat.add_le_add_right hv' (4*(1059-D.natDegree)))
       omega
     · subst M
       rw[show f.jetDepth 10=8 from by simp[Info.jetDepth,h₁,he]]
       exact τ.evenTen g hh hi ht (by omega) hp hv
     exact Nat.zero_le _
    split
    next ho=>
     obtain⟨hl,hv⟩:=hO ho
     split
     next h=>
      subst M
      exact(reserve7Odd (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀).trans
       (Nat.le_add_right ..)
     split
     next h9=>
      subst M
      have hv':=plusReserve9' (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv τ.positive
      rw[show f.jetDepth 9=3 from by simp[Info.jetDepth,h₁,ho]]
      apply le_trans _ (Nat.add_le_add_right hv' (3*(1059-D.natDegree)))
      omega
     exact Nat.zero_le _
    exact Nat.zero_le _
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Info.jetSlope
    split
    next hv=>
     have hx:=slope_fourteen (m:=M) (grid_inj ρ) IRSProfile.card_index hp hb.symm hi
      (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by have:=τ.tight;omega)
     rw[Nat.mul_comm (131071+D.natDegree)] at hx
     have hd':132052≤131071+D.natDegree:=by omega
     exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd') _) hx
    exact Nat.zero_le _
 apply le_trans _ (Nat.le_add_right ..)
 unfold Info.crest
 split
 next hc=>
  obtain⟨y,hy,ht,hdeg⟩:=hcre hc.1 hc.2.1
  have hzero:y 0<M:=by
   have hv:=hc.2.2
   clear * - hv ht hs hdeg
   rw[slope_eq,deg_eq] at ht
   rw[deg_eq] at hdeg
   omega
  have hx:=crest_bound (grid_inj ρ) IRSProfile.card_index hp hy ht hzero (131071+D.natDegree)
  rw[hdeg,Nat.mul_comm (131071+D.natDegree)] at hx
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₀) _) hx
 exact Nat.zero_le _
end
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 34000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k][CharP k 2130706433]{d n:ℕ}{F:k[X][X]}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem tallCollect3(g:Samples pin msg d 178305)(hd:d≤132162)(hf:F≠0)
  (hr:F.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-C (pin i))^(due3 (μ i) j)∣(taylor (C (msg i)) F).coeff j)
  (hm:height d F+d*3≤n):
  1887000≤(∑i,(10-μ i))+(n+(632*(n-1558000)+999)/1000)+22*(132162-d):=by
 have hb:=barrier g hd (rate3Paid.addHeight 111) hf hr (show Covers due3 (rate3.addHeight 10 111) 100000 10 889600 from cover3) hv hm
 change 233203302400+163200*(d*(10+3))≤221916418240+163200*n+100000*∑i,(10-μ i) at hb
 omega

theorem tallCollect4(g:Samples pin msg d 178305)(hd:d≤132162)(hf:F≠0)
  (hr:F.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-C (pin i))^(due4 (μ i) j)∣(taylor (C (msg i)) F).coeff j)
  (hm:height d F+d*4≤n):
  1887000≤(∑i,(10-μ i))+(n+(632*(n-1558000)+999)/1000)+22*(132162-d):=by
 have hb:=barrier g hd (rateEightPaid.addHeight 111) hf hr (show Covers due4 (rateEight.addHeight 8 111) 100000 10 789600 from coverEight) hv hm
 change 206988902400+163200*(d*(8+4))≤178560894788+163200*n+100000*∑i,(10-μ i) at hb
 omega

end Aster71.Odd
end
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
section
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}
open Contact.Triple.LineEight
theorem JetTrace.collectWide(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=6)
  (hbase:QBase H F b)(hn:F≠0)(M κ n:ℕ)(hn₁:n≤M-κ)

  (drop:∀i,lineX (grid ρ i)^(min (μ i) M-κ)∣tube (grid ρ i) (word ρ fam i) F)
  (extra:∀i, ∀j≤10,lineX (grid ρ i)^(min (μ i) M-κ-n)∣tube (grid ρ i) (word ρ fam i) (iter 0 j F)):
  (M-κ)*178305+(M-κ-n)*83839+b*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 obtain⟨hdn,hw⟩:=full_box.mp hbase.mem
 have hb:F.totalDegree ≤251:=by omega
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.mid_high.not_ge (mid_regular_section hh table.toMidSetup
   (full_box.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz))
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz
 have hdeg:=hbase.cost ((fam.g z).map ρ) (131071+D.natDegree) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
 let val:=fun i=>min (μ i) M-κ
 let v:=fun i=>if i∈J then val i else val i-n
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>exact read_order (hs i hi) (drop i)
  have hdiv:lineX (grid ρ i)^(val i-n)∣F:=by
   refine lift_dvd (β:=word ρ fam i) hw hdn (by omega) ?_
   intro j hj
   exact extra i j hj
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans (Nat.le_refl _)
 have hsum:(M-κ)*178305+(M-κ-n)*83839≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hi:(∑_:I,(M-κ-n))=(M-κ-n)*262144:=by simp[IRSProfile.card_index,mul_comm]
  have hj:(∑i:I,if i∈J then min (M-κ) n else (0:ℕ))=min (M-κ) n *178305:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[show(M-κ)*178305+(M-κ-n)*83839=(M-κ-n)*262144+min (M-κ) n*178305 by omega,
   ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v val;split<;>omega)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _

theorem JetTrace.oddSamples(τ:JetTrace ρ fam D S):
  Odd.Samples (grid ρ) (word ρ fam) (131071+D.natDegree) 178305:=by
 refine⟨IRSProfile.card_index,?_,?_⟩
 · intro U V hv
   obtain⟨z,hz,y,hy,hzy⟩:=fam.pair
   have hex:∃a∈fam.labels,U+V*((fam.g a).map ρ)≠0:=by
    by_contra! he
    have hp:=add_left_cancel ((he z hz).trans (he y hy).symm)
    exact fam.distinct hz hy hzy (Polynomial.map_injective ρ ρ.injective (mul_left_cancel₀ hv hp))
   obtain⟨a,ha,hne⟩:=hex
   obtain⟨J,hJ,hits⟩:=chosen ρ fam ha
   exact⟨_,J,(Polynomial.natDegree_map_le ..).trans (τ.fits _ ha),hJ,hits,hne⟩
 intro P m hn hd
 exact roots_bound (J:=univ) (μ:=m) (grid_inj ρ) hn (fun i _=>hd i)

theorem JetTrace.evenTen(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=0):
  1843728≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H+8*(1091-D.natDegree):=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho

 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have short:=τ.short
 have pos:=τ.positive
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hl:v.degree≤12:=by omega
 have h₃:v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 by_cases hlarge:8≤v.degree
 · have hr:=even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
    (131071+D.natDegree) ((14-v.degree)/2) (by omega) (even10 hp hu ht v hq h₃ hl ho)
   interval_cases v.degree<;>omega
 by_cases hex:∃w∈H.support,ord w=6∧w.degree=v.degree∧0<w 0
 · obtain⟨w,hw,hwq,hwdeg,hw₀⟩:=hex
   have hn:=cut_ne hw (by omega)
   have hw₃:w 3≤1:=by
    rw[←Clipped.tag_eq]
    exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hw).trans ht
   let x:=w-Finsupp.single (0:Fin 4) 1
   have hx:x 0+1=w 0∧x 1=w 1∧x 2=w 2∧x 3=w 3:=by
    simp[x,Finsupp.single_apply];omega
   have hd':x.degree+1=w.degree:=by rw[deg_eq,deg_eq];omega
   have hi:ord x=6:=by rw[ord_eq] at hwq ⊢;omega
   have hdiff:pd 0 (cut x H)=cut w H:=by
    unfold cut
    rw[←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
   have hn':cut x H≠0:=fun hz=>hn (by rw[←hdiff,hz,map_zero])
   have hs:=cut_affine hi (fun y hy he=>(hm y hy he).trans (by omega)) hu
   have drop:=low10 hp hu ht x hi (by omega) (by omega) (by omega)
   have hr:=τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(15-x.degree)/2) 1
    (by omega) drop (fun i j _=>beyond hs (drop i) j)
   have up:x.degree≤5:=by omega
   interval_cases x.degree<;>omega
 have hpure:∀y∈H.support,ord y=6→v.degree≤y.degree→y 0=0:=by
  intro y hy he hy'
  by_contra hne
  exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
 have hv0:=hpure v hv hq le_rfl
 have hr:=even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
  (131071+D.natDegree) ((16-v.degree)/2) (by omega) (pure_drop hp hu ht v hq h₃ (by omega) ho hv0 hpure)
 interval_cases v.degree<;>omega

private theorem tallEvenAffine{p n h t:ℕ}(hl:5≤t)(hu:t≤11)(ho:t%2=1)
  (hr:(10-(10-(15-t)/2))*178305+(10-(10-(15-t)/2)-1)*83839+
   t*(131071+h)≤p+n):
  1887000≤p+(n+(632*(n-1558000)+999)/1000)+22*(1091-h):=by
 have hf:1887000≤p+n+22*(1091-h):=by interval_cases t<;>omega
 exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)

private theorem tallEvenFlat{p n h t:ℕ}(hu:t≤6)(ho:t%2=0)
  (hr:(16-t)/2*262144+t*(131071+h)≤p+n):
  1887000≤p+(n+(632*(n-1558000)+999)/1000)+22*(1091-h):=by
 have hf:1887000≤p+n+22*(1091-h):=by interval_cases t<;>omega
 exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)

theorem JetTrace.evenBoost(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=0)(hD:D.natDegree≤1091):
  let level17:ℕ:=altitude (131071+D.natDegree) H
  1887000≤(∑i,(10-μ i))+(level17+(632*(level17-1558000)+999)/1000) +
   22*(1091-D.natDegree):=by
 intro level17
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1887000≤(∑i,(10-μ i))+(level17+(632*(level17-1558000)+999)/1000) +
    22*(1091-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.tallCollect3 τ.oddSamples (by omega) hn' hr
   (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  rw[show 22*(132162-(131071+D.natDegree))=22*(1091-D.natDegree) by omega] at hc
  exact hc
 have via4 (x:Shape) (hx:ord x=6) (hl:x.degree=4) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤8+x.degree)
   (hv:∀i j,j≤8→lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1887000≤(∑i,(10-μ i))+(level17+(632*(level17-1558000)+999)/1000) +
    22*(1091-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.tallCollect4 τ.oddSamples (by omega) hn' hr
   (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  rw[show 22*(132162-(131071+D.natDegree))=22*(1091-D.natDegree) by omega] at hc
  exact hc
 by_cases h222:(pd 2 (pd 2 (pd 2 H)))=0
 swap
 · refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h222
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard222 _ _ hu.le hz (hp i).divides j hj
 by_cases h123:(pd 1 (pd 2 (pd 3 H)))=0
 swap
 · refine via3 (axis22 1 1 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h123
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard123 _ _ hu.le hz (hp i).divides j hj
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho

 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hl:v.degree≤12:=by omega
 have hh₀:summit H≤12:=by rw[hs₁];exact hl
 by_cases h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0
 swap
 · refine via4 (axis22 3 0 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1113
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact evenGuard1113 _ _ hu.le hz h222 h123 (hp i).divides j hj
 by_cases h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0
 swap
 · refine via4 (axis22 2 2 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1122
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact evenGuard1122 _ _ hu.le hz h222 h123 (hp i).divides j hj
 have h₃:v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 by_cases hex:∃w∈H.support,ord w=6∧w.degree=v.degree∧0<w 0
 · obtain⟨w,hw,hwq,hwdeg,hw₀⟩:=hex
   have hn:=cut_ne hw (by omega)
   have hw₃:w 3≤1:=by
    rw[←Clipped.tag_eq]
    exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hw).trans ht
   let x:=w-Finsupp.single (0:Fin 4) 1
   have hx:x 0+1=w 0∧x 1=w 1∧x 2=w 2∧x 3=w 3:=by
    simp[x,Finsupp.single_apply];omega
   have hd':x.degree+1=w.degree:=by rw[deg_eq,deg_eq];omega
   have hi:ord x=6:=by rw[ord_eq] at hwq ⊢;omega
   have hdiff:pd 0 (cut x H)=cut w H:=by
    unfold cut
    rw[←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
   have hn':cut x H≠0:=fun hz=>hn (by rw[←hdiff,hz,map_zero])
   have hs:=cut_affine hi (fun y hy he=>(hm y hy he).trans (by omega)) hu
   have hlo:5≤x.degree:=by
    by_contra! hhx
    have hodd:x.degree%2=1:=by omega
    rw[deg_eq] at hhx hodd
    rw[ord_eq] at hi
    have hvx:(x 1=0∧x 2=3∧x 3=0)∨(x 1=1∧x 2=1∧x 3=1):=by omega
    apply hn'
    unfold cut
    rcases hvx with ⟨a,b,c⟩|⟨a,b,c⟩
    · rw[a,b,c]
      change iter 0 _ (pd 2 (pd 2 (pd 2 H)))=0
      rw[h222]
      exact axisNil _
    rw[a,b,c]
    change iter 0 _ (pd 1 (pd 2 (pd 3 H)))=0
    rw[h123]
    exact axisNil _
   have drop:=drop22 hp hu ht h222 h123 h1113 h1122 x hi (by omega) (by omega) (by omega) hn'
   have hr:=τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(15-x.degree)/2) 1
    (by omega) drop (fun i j _=>beyond hs (drop i) j)
   exact tallEvenAffine (t:=x.degree) hlo (by omega) (by omega) hr
 have hpure:∀y∈H.support,ord y=6→v.degree≤y.degree→y 0=0:=by
  intro y hy he hy'
  by_contra hne
  exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
 have hv0:=hpure v hv hq le_rfl
 have hsmall:v.degree≤6:=by rw[deg_eq];rw[ord_eq] at hq;omega
 have hr:=even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
  (131071+D.natDegree) ((16-v.degree)/2) (by omega) (pure_drop hp hu ht v hq h₃ hsmall ho hv0 hpure)
 exact tallEvenFlat hsmall ho hr

theorem JetTrace.oddSixteen(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hpair:Bevel.topPair H=3)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=1)(hD:D.natDegree≤1091):
  let level16:ℕ:=altitude (131071+D.natDegree) H
  1805200≤(∑i,(10-μ i))+(level16+(level16-1787000+1)/2) +
   22*(1091-D.natDegree):=by
 intro level16
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1805200≤(∑i,(10-μ i))+(level16+(level16-1787000+1)/2) +
    22*(1091-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.viaOdd3 (H:=1091) (h:=D.natDegree) τ.oddSamples (by decide) hD
   hn' hr (μ:=μ)
   (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact hc
 have h222:=three22 hu hpair hb
 refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
 · rw[axisCut]
   exact h222
 · intro y hy he
   rw[axisDegree]
   exact(le_totalDegree hy).trans hb
 intro i j hj
 rw[axisCut]
 exact guard222 _ _ hu.le hz (hp i).divides j hj

theorem JetTrace.oddFifteen(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (ho:summit H%2=1)(hs:topSlope H≤16∨H.totalDegree≤12)(hD:D.natDegree≤1091):
  let level15:ℕ:=altitude (131071+D.natDegree) H
  1804200≤(∑i,(10-μ i))+(level15+(level15-1782000+2)/3) +
   22*(1091-D.natDegree):=by
 intro level15
 have hz:=two_zero ht
 have via3 (x:Shape) (hx:ord x=6) (hl:x.degree=3) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤10+x.degree)
   (hv:∀i j,j≤10→lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1804200≤(∑i,(10-μ i))+(level15+(level15-1782000+2)/3) +
    22*(1091-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.viaOdd3 (H:=1091) (h:=D.natDegree) τ.oddSamples (by decide) hD
   hn' hr (μ:=μ)
   (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact Odd.lower15 (n:=level15) (w:=1091-D.natDegree) hc
 have via4 (x:Shape) (hx:ord x=6) (hl:x.degree=4) (hn:cut x H≠0)
   (hmax:∀y∈H.support,ord y=6→y.degree≤7+x.degree)
   (hv:∀i j,j≤7→lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))):
   1804200≤(∑i,(10-μ i))+(level15+(level15-1782000+2)/3) +
    22*(1091-D.natDegree):=by
  obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw[hl] at hm
  have hc:=Odd.viaOdd4 (H:=1091) (h:=D.natDegree) τ.oddSamples (by decide) hD
   hn' hr (μ:=μ)
   (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
  exact hc
 by_cases h222:(pd 2 (pd 2 (pd 2 H)))=0
 swap
 · refine via3 (axis22 0 3 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h222
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard222 _ _ hu.le hz (hp i).divides j hj
 by_cases h123:(pd 1 (pd 2 (pd 3 H)))=0
 swap
 · refine via3 (axis22 1 1 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h123
   · intro y hy he
     rw[axisDegree]
     exact(le_totalDegree hy).trans hb
   intro i j hj
   rw[axisCut]
   exact guard123 _ _ hu.le hz (hp i).divides j hj
 have hh₀:=tight22 hu ht hs hb h222 h123 ho
 by_cases h1113:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0
 swap
 · refine via4 (axis22 3 0 1) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1113
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact guard1113 _ _ hu.le hz h222 h123 (hp i).divides j hj
 by_cases h1122:(pd 1 (pd 1 (pd 2 (pd 2 H))))=0
 swap
 · refine via4 (axis22 2 2 0) (by rw[axisOrd]<;>decide) (by rw[axisDegree]<;>decide) ?_ ?_ ?_
   · rw[axisCut]
     exact h1122
   · intro y hy he
     rw[axisDegree]
     exact(Finset.le_sup (f:=fun y:Shape=>y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
   intro i j hj
   rw[axisCut]
   exact guard1122 _ _ hu.le hz h222 h123 (hp i).divides j hj
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at ho

 have hm (y:Shape) (hy:y∈H.support) (he:ord y=6):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hc:=small22 (d:=131071+D.natDegree) (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
  h222 h123 h1113 h1122 v hq hv (by omega) ho hm
 change 1831168≤(∑i,(10-μ i))+level15 at hc
 omega

theorem JetTrace.collectWide7(τ:JetTrace ρ fam D S)(g:Nonempty (MidConcrete k fam jets))
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=7)
  (hbase:QBase7 H F b)(hn:F≠0)(M κ n:ℕ)(hn₁:n≤M-κ)

  (drop:∀i,lineX (grid ρ i)^(min (μ i) M-κ)∣tube (grid ρ i) (word ρ fam i) F)
  (extra:∀i, ∀j≤10,lineX (grid ρ i)^(min (μ i) M-κ-n)∣tube (grid ρ i) (word ρ fam i) (iter 0 j F)):
  (M-κ)*178305+(M-κ-n)*83839+b*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 obtain⟨hdn,hw⟩:=full_box.mp hbase.mem
 have hb:F.totalDegree ≤251:=by omega
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.mid_high.not_ge (mid_regular_section hh table.toMidSetup
   (full_box.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz))
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz
 have hdeg:=hbase.cost ((fam.g z).map ρ) (131071+D.natDegree) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
 let val:=fun i=>min (μ i) M-κ
 let v:=fun i=>if i∈J then val i else val i-n
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>exact read_order (hs i hi) (drop i)
  have hdiv:lineX (grid ρ i)^(val i-n)∣F:=by
   refine lift_dvd (β:=word ρ fam i) hw hdn (by omega) ?_
   intro j hj
   exact extra i j hj
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans (Nat.le_refl _)
 have hsum:(M-κ)*178305+(M-κ-n)*83839≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hi:(∑_:I,(M-κ-n))=(M-κ-n)*262144:=by simp[IRSProfile.card_index,mul_comm]
  have hj:(∑i:I,if i∈J then min (M-κ) n else (0:ℕ))=min (M-κ) n *178305:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[show(M-κ)*178305+(M-κ-n)*83839=(M-κ-n)*262144+min (M-κ) n*178305 by omega,
   ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v val;split<;>omega)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _


open Contact.Triple.SevenTen

private theorem tallOrdinaryNumber(q n:ℕ)(hq:620<q)(hl:3≤n)(hn:n≤12)
  (he:n%2=0∨n≤7):
  let κ:=10-max (10-n) ((15-n)/2)
  1754889≤(10-κ)*178305+(10-κ-1)*83839+n*(131071+q):=by
 intro κ
 unfold κ
 interval_cases n<;>omega

theorem JetTrace.tenOrdinary(τ:JetTrace ρ fam D S)(g:Nonempty (MidConcrete k fam jets))
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H=7)
  (hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hD:620<D.natDegree):
  1754889≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H:=by
 have pay (x:Shape) (hx:ord x=7) (hl:x.degree≤12) (ht:x.degree%2=0∨x 0=0)
   (hm:∀y∈H.support,ord y=7→y.degree≤x.degree+1)
   (hn:cut x H≠0)
   (h6:x.degree=7→ ∀(a b c d:ℕ),a+b+c+d=6→ b+2*c+3*d=7 →
    iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0):
   1754889≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H:=by
  have hs:=cut_affine7 hx hm hu
  have drop (i:I):=tenDrop _ _ hu.le hx hl ht h6 (hp i).divides
  have hr:=τ.collectWide7 g hh hu (affineCost7 hn hs) hn 10
   (10-max (10-x.degree) ((15-x.degree)/2)) 1
   (by omega) drop (fun i j _=>beyond7 hs (drop i) j)
  refine(tallOrdinaryNumber _ _ hD ?_ hl ?_).trans hr
  · rw[deg_eq]
    rw[ord_eq] at hx
    omega
  · rw[deg_eq] at ht ⊢
    rw[ord_eq] at hx
    omega
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun y=>ord y=7).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun y=>y.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hm (y:Shape) (hy:y∈H.support) (he:ord y=7):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hn':=cut_ne hv (by omega)
 by_cases hpar:v.degree%2=0
 · exact pay v hq (by omega) (Or.inl hpar)
    (fun y hy hz=>Nat.le_succ_of_le (hm y hy hz)) hn' (by intro;omega)
 by_cases h₀:0<v 0
 · let w:=v-Finsupp.single (0:Fin 4) 1
   have hw:w 0+1=v 0∧w 1=v 1∧w 2=v 2∧w 3=v 3:=by
    simp[w,Finsupp.single_apply];omega
   have hd':w.degree+1=v.degree:=by rw[deg_eq,deg_eq];omega
   have hi:ord w=7:=by rw[ord_eq] at hq ⊢;omega
   have hdiff:pd 0 (cut w H)=cut v H:=by
    unfold cut
    rw[←iter_more,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]
   have hn'':cut w H≠0:=fun hz=>hn' (by rw[←hdiff,hz,map_zero])
   exact pay w hi (by omega) (Or.inl (by omega))
    (fun y hy hz=>(hm y hy hz).trans hd'.ge) hn'' (by intro;omega)
 have hsmall:v.degree≤7:=by rw[ord_eq] at hq;rw[deg_eq];omega
 by_cases h6:∃y:Shape,ord y=7∧y.degree=6∧cut y H≠0
 · obtain⟨y,hy,hd,hn⟩:=h6
   exact pay y hy (by omega) (Or.inl (by omega))
    (fun z hz ho=>(hm z hz ho).trans (by omega)) hn (by intro;omega)
 refine pay v hq (by omega) (Or.inr (by omega))
  (fun y hy hz=>Nat.le_succ_of_le (hm y hy hz)) hn' ?_
 intro _ a b c d hdeg hord
 by_contra hne
 let y:Shape:=Finsupp.equivFunOnFinite.symm ![a,b,c,d]
 have hy:ord y=7:=by rw[ord_eq];exact hord
 have hdy:y.degree=6:=by rw[deg_eq];exact hdeg
 exact h6 ⟨y,hy,hdy,hne⟩

end
section
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
theorem JetTrace.twice_floor14(τ:JetTrace ρ fam D S)(q:ℕ)
  (hs:twoSpare14 ρ fam E H)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  2*q*178305-132162≤(∑i,((q-μ i)+(q-1-μ i))) +
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) H):=by
 unfold twoSpare14 at hs
 obtain⟨z,hz,z',hz',hne⟩:=Finset.one_lt_card.mp hs
 obtain⟨hz,hn⟩:=mem_filter.mp hz
 obtain⟨hz',hn'⟩:=mem_filter.mp hz'
 obtain⟨J,hc,hJ⟩:=chosen ρ fam hz
 obtain⟨V,hc',hV⟩:=chosen ρ fam hz'
 have hf (z:K) (hz:z∈fam.labels):
   ((fam.g z).map ρ).natDegree≤131071+D.natDegree:=
  (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hpair:(J ∩ V).card≤132162:=by
  have hne':(fam.g z).map ρ≠(fam.g z').map ρ:=
   fun he=>fam.distinct hz hz' hne ((Polynomial.map_injective _ ρ.injective) he)
  have hx:(J ∩ V).card≤((fam.g z).map ρ-(fam.g z').map ρ).natDegree:=by
   apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (sub_ne_zero.mpr hne') (grid_inj ρ).injOn
   intro i hi
   rw[Polynomial.eval_sub,hJ i (mem_inter.mp hi).1,hV i (mem_inter.mp hi).2,sub_self]
  have hd:=hx.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (hf z hz) (hf z' hz')))
  have:=τ.tight
  omega
 have short (w:K) (hw:w∈fam.labels)
   (hnw:eval (jets w) (toE H)≠0)
   (A:Finset I)(ha:A.card=178305)
   (hsw:∀i∈A,((fam.g w).map ρ).eval (grid ρ i)=word ρ fam i):
   q*178305≤(∑i∈A,(q-μ i))+altitude (131071+D.natDegree) H:=by
  have hn:eval (state ((fam.g w).map ρ)) H≠0:=fun he=>hnw (read_zero.mpr he)
  have hr:=(roots_bound (J:=A) (μ:=μ) (grid_inj ρ) hn
   (fun i h=>read_order (hsw i h) (hp i).divides)).trans (read_degree (hf w hw) H)
  have h:=sum_shortfall A μ 1 q
  simp only[ha,one_mul] at h
  exact h.trans (Nat.add_le_add_left hr _)
 have h₁:=short z hz hn J hc hJ
 have h₂:=short z' hz' hn' V hc' hV
 have hU:(∑i∈J ∪ V,(q-μ i))≤ ∑i,(q-μ i):=
  sum_le_univ_sum_of_nonneg (fun i=>Nat.zero_le _)
 have hI:(∑i∈J ∩ V,(q-μ i))≤(∑i,(q-1-μ i))+132162:=by
  refine le_trans (show(∑i∈J ∩ V,(q-μ i)) ≤
   ∑i∈J ∩ V,((q-1-μ i)+1) from sum_le_sum fun _ _=>by omega) ?_
  rw[sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  exact Nat.add_le_add (sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)) hpair
 have hu:=Finset.sum_union_inter (f:=fun i=>q-μ i) (s₁:=J) (s₂:=V)
 rw[sum_add_distrib]
 clear * - h₁ h₂ hU hI hu
 omega

theorem JetTrace.grant(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hf:MidMeans ρ fam E H f)
  (hd:980<D.natDegree)(hb:f.b=H.totalDegree)(hu:f.u=Raw.index H)
  (hs:topSlope H=f.b+j)
  (hD:f.family=2→ Clipped.endWeight H=2)
  (hpair:f.family=2→Bevel.topPair H=f.r)
  (hpairL:f.family=1→Bevel.topPair H=f.r)
  (hL:f.family=1→Raw.index H=6∧Clipped.endWeight H≤1)
  (hcre:f.family=0→3≤f.parity →
   ∃y∈H.support,Finsupp.weight Aster71.Bevel.slope y=topSlope H∧y.degree=f.parity)
  (hE:f.parity=1→f.b≤13∧summit H%2=0)
  (hO:f.parity=2→f.b≤13∧summit H%2=1)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (f.tallFund j).tallMet (altitude (131071+D.natDegree) H) D.natDegree μ:=by

 intro M
 by_cases h23:23≤M
 · simp only[Info.tallFund,Info.tallCommon,Vault.work,Vault.level,if_pos h23]
   split
   next hc=>
    exact(τ.twice_floor14 (Vault.pairOrder M) (hf.spare hc) hp).trans (Nat.le_add_right ..)
   exact Nat.zero_le _
 by_cases hother:M=22∨M=21∨M=20∨M=19∨M=18
 · have hskip:18≤M:=by omega
   have h17:M≠17:=by omega
   have h16:M≠16:=by omega
   have h15:M≠15:=by omega
   simp only[Info.tallFund,if_neg h23,if_neg h17,if_neg h16,if_neg h15,if_pos hskip]
   exact Nat.zero_le _
 have h22:M≠22:=by omega
 have h21:M≠21:=by omega
 have h20:M≠20:=by omega
 have h19:M≠19:=by omega
 have h18:M≠18:=by omega
 by_cases h17:M=17
 · simp only[Info.tallFund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_pos h17]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hE hc.2.1
    rw[show f.tallDepth 17=22 from by simp[Info.tallDepth]]
    exact τ.evenBoost g hh hi ht (by omega) hp hv τ.tight
   exact Nat.zero_le _
 by_cases h16:M=16
 · simp only[Info.tallFund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_pos h16]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    have hq:Bevel.topPair H=3:=(hpairL hc.1).trans hc.2.2.2
    rw[show f.tallDepth 16=22 from by simp[Info.tallDepth]]
    exact τ.oddSixteen g hh hi ht hq (by omega) hp hv τ.tight
   exact Nat.zero_le _
 by_cases h15:M=15
 · simp only[Info.tallFund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_pos h15]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    rw[show f.tallDepth 15=22 from by simp[Info.tallDepth]]
    exact τ.oddFifteen g hh hi ht (by omega) hp hv (by omega) τ.tight
   exact Nat.zero_le _
 have hskip:¬18≤M:=by omega
 simp only[Info.tallFund,max_le_iff,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_neg h15,if_neg h18,if_neg hskip]
 have h₀:131071≤131071+D.natDegree:=Nat.le_add_right ..
 constructor
 · apply le_trans _ (Nat.le_add_right ..)
   unfold Info.tallCommon
   rw[if_neg h23]
   split
   next hv=>
    have ht:=hf.spare hv
    unfold twoSpare14 at ht
    obtain⟨z,hm,_,_,_⟩:=Finset.one_lt_card.mp ht
    obtain⟨hz,hz'⟩:=mem_filter.mp hm
    obtain⟨J,hc,hs'⟩:=chosen ρ fam hz
    exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
     hs' hc hp (fun he=>hz' (read_zero.mpr he)) M
   exact Nat.zero_le _
 split
 next h₂=>
  split
  next hc=>
   have hm:M=10:=hc.2.2
   subst M
   exact(τ.tenOrdinary g.table hh (by omega) (by omega) hp (by omega)).trans (Nat.le_add_right ..)
  exact Nat.zero_le _
 split
 next h₁=>
  obtain⟨hi,ht⟩:=hL h₁
  rw[max_le_iff,max_le_iff]
  refine⟨?_,?_,?_⟩
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Info.linear
    split_ifs with hl he he' he''
    · subst M
      exact reserve7 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · subst M
      exact reserve8 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · subst M
      exact reserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · exact Nat.zero_le _
    exact Nat.zero_le _
  · unfold Info.tallSummit
    split
    next he=>
     obtain⟨hl,hv⟩:=hE he
     split
     next h5=>
      have:M=5:=h5.2.2
      subst M
      exact(slope_five_peak (grid_inj ρ) IRSProfile.card_index hp (by omega) hi
       (by omega) (131071+D.natDegree) (by omega)).trans (Nat.le_add_right ..)
     split_ifs with ha ha'
     · subst M
       have hv':=plusReserve8' (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv τ.positive
       rw[show f.tallDepth 8=4 from by simp[Info.tallDepth,h₁,he]]
       apply le_trans _ (Nat.add_le_add_right hv' (4*(1091-D.natDegree)))
       omega
     · subst M
       rw[show f.tallDepth 10=8 from by simp[Info.tallDepth,h₁,he]]
       exact τ.evenTen g hh hi ht (by omega) hp hv
     exact Nat.zero_le _
    split
    next ho=>
     obtain⟨hl,hv⟩:=hO ho
     split
     next h=>
      subst M
      exact(reserve7Odd (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀).trans
       (Nat.le_add_right ..)
     split
     next h9=>
      subst M
      have hv':=plusReserve9' (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv τ.positive
      rw[show f.tallDepth 9=3 from by simp[Info.tallDepth,h₁,ho]]
      apply le_trans _ (Nat.add_le_add_right hv' (3*(1091-D.natDegree)))
      omega
     exact Nat.zero_le _
    exact Nat.zero_le _
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Info.tallSlope
    split
    next hv=>
     have hx:=slope_fourteen (m:=M) (grid_inj ρ) IRSProfile.card_index hp hb.symm hi
      (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by have:=τ.tight;omega)
     rw[Nat.mul_comm (131071+D.natDegree)] at hx
     have hd':132052≤131071+D.natDegree:=by omega
     exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd') _) hx
    exact Nat.zero_le _
 apply le_trans _ (Nat.le_add_right ..)
 unfold Info.crest
 split
 next hc=>
  obtain⟨y,hy,ht,hdeg⟩:=hcre hc.1 hc.2.1
  have hzero:y 0<M:=by
   have hv:=hc.2.2
   clear * - hv ht hs hdeg
   rw[slope_eq,deg_eq] at ht
   rw[deg_eq] at hdeg
   omega
  have hx:=crest_bound (grid_inj ρ) IRSProfile.card_index hp hy ht hzero (131071+D.natDegree)
  rw[hdeg,Nat.mul_comm (131071+D.natDegree)] at hx
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₀) _) hx
 exact Nat.zero_le _
end
end Aster71.Swell
end
end
