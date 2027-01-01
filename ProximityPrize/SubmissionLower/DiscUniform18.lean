import ProximityPrize.SubmissionLower.HarvestPlus18
import ProximityPrize.SubmissionLower.DiscCenter18
import ProximityPrize.SubmissionLower.DiscNine18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def sixTable:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 6,0,5,(4,1,0),t=>if t=0 then 24 else if t=1 then 4 else 0
 | 6,0,5,(6,0,0),t=>if t=0 then 4 else 0
 | 6,1,5,(4,1,0),t=>if t=0 then -50 else if t=1 then -10 else if t=8 then -10 else
   if t=2 then 2 else if t=32 then -10 else if t=3 then 2 else 0
 | 6,1,5,(6,0,0),t=>if t=0 then -20 else if t=1 then -4 else if t=8 then -4 else
   if t=32 then -4 else 0
 | _,_,_,_,_=>0
def sixRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (sixTable u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem six_rules{z:ℕ}(hz:z≤1):sixRules 6 z 5 (4-z)=true:=by
 interval_cases z<;>decide+kernel
theorem recover_six{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:sixRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (sixTable u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
theorem nnb1[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:sixRules u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←pos_ord,head_pos,h₀]
  simpa only[head_pos] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=recover_six hu h₀ hn hr
 have h₁:=probe_plus_diff hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit4 (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+r≤ν.degree+z+j
 omega
end Aster71.Contact.Harvest
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Contact Layers Raw Census Harvest Scalar7109.Discs
open scoped Classical Pointwise
variable{k ι:Type} [Field k][Fintype ι][CharP k 2130706433]{pin msg:ι→k}
 {μ:ι→ℕ}{H:Form k}{ν:Shape}
theorem four_local(hν:ν 0=0)(hw:ord ν=6)(hH:Raw.index H=6)
  (hne:fiber H ν≠0)
  (hm:∀i,Precision (pin i) (msg i) H (μ i))
  (hmin:∀x∈H.support,ord x=6→5≤size (pos x)):LocalLaw pin msg μ H ν 10:=by
 intro i
 have hu:6=6∨6=7:=Or.inl rfl
 refine⟨(nbn3 hu hν hw hH (fiber_coeff H ν) hne (hm i)
  (fun x hx h=>(by omega:3≤5).trans (hmin x hx h))).1,?_⟩
 obtain⟨j,hj,he⟩:=attained hne (pin i) (msg i) 2
 rw[he]
 let z:=Polynomial.rootMultiplicity (pin i)
  ((Polynomial.taylor (Polynomial.C (msg i)) (fiber H ν)).coeff j)
 change μ i+4≤ν.degree+(2*z+j)
 have hh:=(na2t hu hν hw hH (fiber_coeff H ν) (hm i) hj
  (by decide:3≤5) le_rfl hmin).2.2
 change 2*μ i+5≤2*(ν.degree+j)+3*z at hh
 by_cases hz:z≤1
 · have h₀:=nnb1 hu hν hw hH (fiber_coeff H ν) (hm i) hj hmin
    (six_rules hz) (by omega)
   change μ i+(4-z)≤ν.degree+z+j at h₀
   omega
 omega
def SixCase(t u:ℕ):Prop:=
 (t=2∧u=6)∨(3≤t∧t≤4∧u=7)∨(5≤t∧t≤6∧u=10)
theorem peak_six(hH:H≠0)(hu:Raw.index H=6)
  (hm:∀i,Precision (pin i) (msg i) H (μ i)):
  ∃(ν:Shape) (u:ℕ),fiber H ν≠0∧SixCase ν.degree u∧LocalLaw pin msg μ H ν u:=by
 let T:=H.support.filter fun x=>ord x=6
 have hT:T.Nonempty:=by
  obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
  exact⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨x,hx,ht⟩:=T.exists_min_image (fun x=>size (pos x)) hT
 obtain⟨hx,hw⟩:=mem_filter.mp hx
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx
 have hν:ν 0=0:=Finsupp.erase_same
 have hw':ord ν=6:=by simpa[ν,ord_eq] using hw
 have hd:ν.degree=size (pos x):=by simp[ν,pos_degree,size,pos]
 have hmin (n:ℕ) (hn:n≤ν.degree) (y:Shape) (hy:y∈H.support) (hw:ord y=6):
   n≤size (pos y):=(hn.trans hd.le).trans (ht y (mem_filter.mpr ⟨hy,hw⟩))
 have hh:2≤ν.degree∧ν.degree≤6:=by rw[deg_eq];rw[ord_eq] at hw';omega
 by_cases h₂:ν.degree=2
 · exact⟨ν,6,hf,Or.inl ⟨h₂,rfl⟩,localLaw_of_precision (Or.inl rfl) hν hw' hu hf hm⟩
 by_cases h₅:5≤ν.degree
 · exact⟨ν,10,hf,Or.inr (Or.inr ⟨h₅,hh.2,rfl⟩),four_local hν hw' hu hf hm (hmin 5 h₅)⟩
 refine⟨ν,7,hf,Or.inr (Or.inl ⟨by omega,by omega,rfl⟩),?_⟩
 exact fun i=>nbn3 (Or.inl rfl) hν hw' hu (fiber_coeff H ν) hf (hm i) (hmin 3 (by omega))
end Aster71.Disc18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.DiscDone18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 DiscMark18 Aster71.Biv
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F H:Form k}{a b u j q c t n w:ℕ}
 {ν:Shape}{μ:I→ℕ}
def sixBar(B a b w c:ℕ):AffineBar:=
 ⟨a+b,b*2*262144+w*(132145*B),w,(a+b)*2*262144+c*(B-2)⟩
theorem six_delta{B:ℕ}(ht:t≤B)(h:SixCase t u)
  (hc:(2*a+b)*262144≤2*c):
  (a+b)*t*262144+c*(B-t)+b*2*262144 ≤
   (a+b)*2*262144+c*(B-2)+b*((u+2)/3)*262144:=by
 have h₂:2≤t:=by unfold SixCase at h;omega
 rw[show B-2=B-t+(t-2) by omega,mul_add c]
 rw[add_mul (2*a) b] at hc
 rcases h with ⟨rfl,rfl⟩|⟨h₁,h₃,rfl⟩|⟨h₁,h₃,rfl⟩
 · simp
 · interval_cases t<;>norm_num<;>nlinarith only[hc,Nat.zero_le b,Nat.zero_le c]
 · interval_cases t<;>norm_num<;>nlinarith only[hc,Nat.zero_le b,Nat.zero_le c]
include E in
theorem six_uniform(hp:CenterProfile 132145 n a b w c)
  (hc:(2*a+b)*262144≤2*c)(hw:w*132145≤c)
  (hf:fiber H ν≠0)(hd:H.totalDegree≤n+2)
  (hl:LineCap (grid ρ) (word ρ fam) 132145 a b w c (fiber H ν))
  (hu:SixCase ν.degree u)(hv:LocalLaw (grid ρ) (word ρ fam) μ H ν u):
  (sixBar H.totalDegree a b w c).Pays (altitude 132145 H) (∑i,μ i):=by
 have ht:=fiber_degree hf
 have he:=six_delta (by omega:ν.degree≤H.totalDegree) hu hc
 have hv':=center_total_rate E (grid_inj ρ) IRSProfile.card_index hp hf
  (by unfold SixCase at hu;omega) hl hw hv
 change (a+b)*(∑i,μ i)+b*((u+2)/3)*262144+w*(132145*H.totalDegree) ≤
  w*altitude 132145 H+(a+b)*ν.degree*262144+c*(H.totalDegree-ν.degree) at hv'
 simp only[sixBar,AffineBar.Pays]
 omega
def Checked(n a b w c:ℕ):=
 CenterProfile 132145 n a b w c∧(2*a+b)*262144≤2*c∧w*132145≤c
def Charged(B q j:ℕ)(z:AffineBar)(a b w c:ℕ):=
 ∀L S h U:ℕ,132145*B≤L→ L≤j→132145≤h→U≤262144 →
  w*h+c<(a+b)*U+w*132145→z.Pays L S →
  ∃x:DiscMark18.Row,x.test B 6 (unit18*q) 1=true∧x.financed B 6 h L S U
theorem six_quote{B e f g ℓ:ℕ}(hl:Reach18.High B 6 (unit18*q) j)
  (hq:0<q)(hj:j≤(B+6)*178295)(hb:B≤n+2)
  (h₁:Checked n e f g ℓ)(hfit:(e+f)*215994≤ℓ)
  (h₂:Checked n a b w c)
  (hmark:Charged B q j (sixBar B e f g ℓ) a b w c)
  (x:MeanRow)(hx:x.check B 6 (unit18*q+1) (132145*B) j (sixBar B a b w c)=true):
  Bound18 B 6 q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H setup pkt r hd hu
 subst B
 obtain⟨s,hs⟩:=hl.high
 have hq':=hl.tall
 rw[←hu] at hs hq'
 have ht:=Nat.le_of_lt_succ (High18.upper r.toAtom r.full setup
  (pkt.widebox r.toAtom) pkt.fits r.large hq' hs)
 have he:=ht.trans hj
 have lo:=altitude_degree 132145 r.prime.ne_zero
 choose μ hm using fun i=>precision_exists r.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨ν,u,hf,hν,hv⟩:=peak_six r.prime.ne_zero hu hm
 by_cases hcap:LineCap (grid ρ) (word ρ fam) 132145 a b w c (fiber H ν)
 · have hz:=six_uniform (E:=E) h₂.1 h₂.2.1 h₂.2.2 hf hb hcap hν hv
   rw[←hu] at hx he
   have hh:=quote_weight r.toAtom r.full setup (pkt.widebox r.toAtom) pkt.fits he hm hx lo ht hz
   exact(not_lt_of_ge (Nat.cast_le.mpr r.large:((unit18*q+1:ℕ):ℚ)≤_)) hh
 obtain⟨P,hp,hdeg,hex⟩:=marked_fail hcap
 have hcost:=h₁.1.constant
 have hd':132145≤height 132145 P:=by
  have:=height_floor hp.ne_zero 132145
  simpa only[hdeg,mul_one] using this
 have hcov:=(fits_data ρ pkt.fits).lineCap (grid_inj ρ) IRSProfile.card_index
  (by omega:e+f≤g) (c:=ℓ) hfit (fiber H ν)
 have hz:=six_uniform (E:=E) h₁.1 h₁.2.1 h₁.2.2 hf hb hcov hν hv
 obtain⟨row,hrow,hpay⟩:=hmark _ _ _ _ lo ht hd' (agree_total_le IRSProfile.card_index hp hdeg _ _) hex hz
 rw[←hu] at hrow hpay
 exact r.large.not_ge (row.linear r.toAtom r.full setup pkt.fits hm hp hdeg
  (Nat.mul_pos (by decide) hq) hrow hpay)
end Aster71.Contact.DiscDone18
end
end
