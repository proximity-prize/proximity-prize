import ProximityPrize.SubmissionLower.SevenMiddle18
import ProximityPrize.SubmissionLower.SixRate18
import ProximityPrize.SubmissionLower.DiscNine18
import ProximityPrize.SubmissionLower.MoveProof18
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def tableOuter:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 7,0,4,(1,3,0),t=>if t=0 then 28 else if t=1 then 20 else if t=2 then 12 else if t=3 then 4 else 0
 | 7,0,4,(2,1,1),t=>if t=0 then 84 else if t=1 then 36 else if t=8 then 16 else if t=2 then 8 else if t=9 then 4 else 0
 | 7,0,4,(3,2,0),t=>if t=0 then 56 else if t=1 then 20 else if t=2 then 4 else 0
 | 7,0,4,(4,0,1),t=>if t=0 then 28 else if t=1 then 4 else if t=8 then 4 else 0
 | 7,0,4,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,4,(7,0,0),t=>if t=0 then 4 else 0
 | 7,0,5,(3,2,0),t=>if t=0 then 56 else if t=1 then 20 else if t=2 then 4 else 0
 | 7,0,5,(4,0,1),t=>if t=0 then 28 else if t=1 then 4 else if t=8 then 4 else 0
 | 7,0,5,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,5,(7,0,0),t=>if t=0 then 4 else 0
 | 7,0,6,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,6,(7,0,0),t=>if t=0 then 4 else 0
 | 7,0,7,(7,0,0),t=>if t=0 then 4 else 0
 | 7,1,7,(7,0,0),t=>if t=0 then -24 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 7,5,6,(5,1,0),t=>if t=0 then -28 else if t=1 then -24 else if t=8 then -24 else if t=2 then -20 else if t=32 then -24 else if t=9 then -20 else if t=3 then -16 else if t=16 then -20 else if t=33 then -20 else if t=10 then -16 else if t=4 then -12 else if t=40 then -20 else if t=17 then -16 else if t=34 then -16 else if t=11 then -12 else if t=5 then -8 else if t=64 then -20 else if t=24 then -16 else if t=41 then -16 else if t=18 then -12 else if t=35 then -12 else if t=12 then -8 else if t=6 then -4 else 0
 | 7,5,6,(7,0,0),t=>if t=0 then -24 else if t=1 then -20 else if t=8 then -20 else if t=2 then -16 else if t=32 then -20 else if t=9 then -16 else if t=3 then -12 else if t=16 then -16 else if t=33 then -16 else if t=10 then -12 else if t=4 then -8 else if t=40 then -16 else if t=17 then -12 else if t=34 then -12 else if t=11 then -8 else if t=5 then -4 else if t=64 then -16 else if t=24 then -12 else if t=41 then -12 else if t=18 then -8 else if t=35 then -8 else if t=12 then -4 else 0
 | 7,6,7,(7,0,0),t=>if t=0 then 4 else if t=1 then 4 else if t=8 then 4 else if t=2 then 4 else if t=32 then 4 else if t=9 then 4 else if t=3 then 4 else if t=16 then 4 else if t=33 then 4 else if t=10 then 4 else if t=4 then 4 else if t=40 then 4 else if t=17 then 4 else if t=34 then 4 else if t=11 then 4 else if t=5 then 4 else if t=64 then 4 else if t=24 then 4 else if t=41 then 4 else if t=18 then 4 else if t=35 then 4 else if t=12 then 4 else if t=6 then 4 else 0
 | _,_,_,_,_=>0
def outerRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (tableOuter u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem nrH2:outerRules 7 0 4 4=true :=Kq
theorem nrH3:outerRules 7 0 5 5=true :=Kq
theorem nrH4:outerRules 7 0 6 6=true :=Kq
theorem nrH5:outerRules 7 0 7 7=true :=Kq
theorem nrH6:outerRules 7 1 7 4=true :=Kq
theorem nrH7:outerRules 7 5 6 1=true :=Kq
theorem nrH8:outerRules 7 6 7 1=true :=Kq
theorem recover_outer{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:outerRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (tableOuter u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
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
theorem nB2G[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:outerRules u (Polynomial.rootMultiplicity α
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
 obtain⟨f,hf,hf'⟩:=recover_outer hu h₀ hn hr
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
open Scalar7109.Discs
theorem edge_loss[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=7)(hH:Raw.index H=7)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=7→n≤size (pos x))
  (hn:3≤n)(hn':n≤7):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+(if n=6 then 5 else if n=7 then 6 else n)≤ν.degree+3*z+j ∧
  3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have hh (k r t:ℕ) (ht:t≤n) (hx:outerRules 7 k t r=true)
   (hr:r≤7)(he':z=k):m+r≤ν.degree+z+j:=
  nB2G (Or.inr rfl) hν hw hH he hm hj
   (fun x h h'=>ht.trans (hmin x h h')) (by rw[←he'] at hx;exact hx) hr
 have h₀:=na2t (Or.inr rfl) hν hw hH he hm hj (n:=min n 5)
  (by omega) (by omega) (fun x h h'=>(min_le_left ..).trans (hmin x h h'))
 have h₁ (h:5≤n):=nb2V hν hw hH he hm hj hmin h
 change m+(if n=6 then 5 else if n=7 then 6 else n)≤ν.degree+3*z+j ∧
  3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j
 by_cases hz:z=0
 · have h₄:=hh 0 4 4
   have h₅:=hh 0 5 5
   have h₆:=hh 0 6 6
   have h₇:=hh 0 7 7
   by_cases hn₇:7≤n
   · have:=h₇ hn₇ nrH5 Dp hz
     split_ifs<;>omega
   by_cases hn₆:6≤n
   · have:=h₆ hn₆ nrH4 Dp hz
     split_ifs<;>omega
   by_cases hn₅:5≤n
   · have:=h₅ hn₅ nrH3 Dp hz
     split_ifs<;>omega
   by_cases hn₄:4≤n
   · have:=h₄ hn₄ nrH2 Dp hz
     split_ifs<;>omega
   split_ifs<;>omega
 by_cases hn₅:5≤n
 · have ht:=h₁ hn₅
   by_cases h:z=1∧7≤n
   · have:=hh 1 4 7 h.2 nrH6 Dp h.1
     split_ifs<;>omega
   by_cases h:z=5∧6≤n
   · have:=hh 5 1 6 h.2 nrH7 Dp h.1
     split_ifs<;>omega
   by_cases h:z=6∧7≤n
   · have:=hh 6 1 7 h.2 nrH8 Dp h.1
     split_ifs<;>omega
   split_ifs<;>omega
 split_ifs<;>omega
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.FluxSeven18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
open Scalar7109.Discs
def order4(n:ℕ):=if n=6 then 5 else if n=7 then 6 else n
theorem extra_law(hν:ν 0=0)(hw:ord ν=7)(hf:fiber H ν≠0)
  (hu:Raw.index H=7)(hn:3≤ν.degree)(hn':ν.degree≤7)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (∀i,μ i+order4 ν.degree≤ν.degree+level (grid ρ i) (word ρ fam i) 3 (fiber H ν)) ∧
  (∀i,3*μ i+ν.degree≤3*ν.degree+Hexa18.narrow (grid ρ i) (word ρ fam i) (fiber H ν)) ∧
  (∀i,μ i+ν.degree≤ν.degree+level (grid ρ i) (word ρ fam i) 4 (fiber H ν)):=by
 refine⟨?_,?_,?_⟩
 · intro i
   obtain⟨j,hj,he⟩:=attained hf (grid ρ i) (word ρ fam i) 3
   have h:=(Harvest.edge_loss hν hw hu (fiber_coeff H ν) (hm i) hj hmin hn hn').1
   unfold order4
   rw[he]
   omega
 · intro i
   obtain⟨j,hj,he⟩:=Hexa18.narrow_attain hf (grid ρ i) (word ρ fam i)
   have h:=(Harvest.edge_loss hν hw hu (fiber_coeff H ν) (hm i) hj hmin hn hn').2.1
   rw[he]
   omega
 intro i
 obtain⟨j,hj,he⟩:=attained hf (grid ρ i) (word ρ fam i) 4
 have h:=(Harvest.edge_loss hν hw hu (fiber_coeff H ν) (hm i) hj hmin hn hn').2.2
 rw[he]
 omega
def norm6(a r p o f g:ℕ):=a+r+2*p+o+3*f+g
def sixBar(b n a r p o f g w c:ℕ):AffineBar:=
 ⟨norm6 a r p o f g,(r*((order2 n+2)/3)+p*order3 n+o*order4 n+f*n+g*n)*262144+w*(132145*b),
  w,norm6 a r p o f g*n*262144+c*(b-n)⟩
include E in
theorem sixPay{a r p o f g w c d:ℕ}
  (hν:ν 0=0)(hw:ord ν=7)(hf:fiber H ν≠0)
  (hu:Raw.index H=7)(hn:3≤ν.degree)(hn':ν.degree≤7)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (h:Hexa18.Net 132145 d a r p o f g w c)(hd:H.totalDegree≤d+ν.degree)
  (hl:Hexa18.Line (grid ρ) (word ρ fam) 132145 a r p o f g w c (fiber H ν))
  (hc:w*132145≤c):
  (sixBar H.totalDegree ν.degree a r p o f g w c).Pays (altitude 132145 H) (∑i,μ i):=by
 obtain⟨h₁,h₂⟩:=combined hν hw hf hu hn hmin hm
 obtain⟨h₃,h₄,h₅⟩:=extra_law hν hw hf hu hn hn' hmin hm
 have ht:=Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc
  h₁ h₂ h₃ h₄ h₅
 simp only[sixBar,norm6,AffineBar.Pays,add_assoc]
 simpa only[add_assoc] using ht
end Aster71.Contact.FluxSeven18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 70000000
set_option maxRecDepth 64000
namespace Aster71.Contact.FluxSeven18
open Disc18
theorem jet_net3:Hexa18.Net 132145 14 24755 11829 0 4328 3029 0 73514 10255956633:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨49999,0,99998,2,by decide+kernel⟩
 · exact⟨8488,5349,83022,1,by decide+kernel⟩
 · exact⟨30813,8915,265113,3,by decide+kernel⟩
 · exact⟨49999,0,665105,6,by decide+kernel⟩
 · exact⟨19186,0,408128,3,by decide+kernel⟩
 · exact⟨36757,0,848034,6,by decide+kernel⟩
 · exact⟨49999,0,1683694,10,by decide+kernel⟩
 · exact⟨20746,149,986466,5,by decide+kernel⟩
 · exact⟨235659,2195,11684856,58,by decide+kernel⟩
 · exact⟨35041,1177,2288419,10,by decide+kernel⟩
 · exact⟨361040,19249,30980850,119,by decide+kernel⟩
 · exact⟨39377,818,3418125,13,by decide+kernel⟩
 · exact⟨49999,0,5122914,18,by decide+kernel⟩
end Aster71.Contact.FluxSeven18
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 70000000
set_option maxRecDepth 64000
namespace Aster71.Contact.FluxSeven18
open Disc18
theorem jet_net4:Hexa18.Net 132145 13 19260 5948 3844 4813 4097 0 73515 10229174878:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨25000,0,50000,1,by decide+kernel⟩
 · exact⟨43894,24808,412212,5,by decide+kernel⟩
 · exact⟨145737,38697,1225578,14,by decide+kernel⟩
 · exact⟨25000,0,331106,3,by decide+kernel⟩
 · exact⟨6250,0,139143,1,by decide+kernel⟩
 · exact⟨24505,0,568755,4,by decide+kernel⟩
 · exact⟨5000,0,170345,1,by decide+kernel⟩
 · exact⟨266309,7756,13126610,65,by decide+kernel⟩
 · exact⟨24505,0,1224785,6,by decide+kernel⟩
 · exact⟨316309,17191,21288064,91,by decide+kernel⟩
 · exact⟨530364,32371,41241228,164,by decide+kernel⟩
 · exact⟨24505,0,2125236,8,by decide+kernel⟩
end Aster71.Contact.FluxSeven18
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.FluxSeven18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n Δ ζ h:ℕ}
open DiscMark18 DiscDone18 MarkMove18
def Split(b j Δ ζ n:ℕ):Prop:=
 ∃a r p o f g w c d:ℕ,Hexa18.Net 132145 d a r p o f g w c ∧
  b≤d+n∧w*132145≤c ∧
  (∀L S:ℕ,132145*b≤L→ L≤j→(sixBar b n a r p o f g w c).Pays L S →
   178295*S≤262144*(46150-Δ)+262144*L) ∧
  (∀m U:ℕ,132145≤m→w*m+c<norm6 a r p o f g*U+w*132145 →
   262144*(m+ζ)≤178295*U)
def thin_rule(Δ:ℕ):Rule:=
 ⟨178295,0,262144,262144*(46150-Δ),0,0⟩
def tag_rule(b ζ:ℕ):Rule:=
 ⟨178295,0,0,178295*(b+7)*262144,262144*(132145+ζ),262144⟩
theorem shift_height(hh:h≤1074)(H:Form k):
  altitude 132145 H+h*H.totalDegree≤altitude (131071+h) H+1074*H.totalDegree:=by
 have hx:altitude 132145 H≤altitude (131071+h) H+(1074-h)*H.totalDegree:=by
  apply altitude_iff.mpr
  intro i hi
  have hl:i.degree≤H.totalDegree:=Finset.le_sup (f:=fun x=>x.degree) hi
  rw[show 132145=131071+h+(1074-h) by omega,add_mul,←add_assoc]
  exact Nat.add_le_add (Raw.ceiling _ H i hi) (Nat.mul_le_mul_left _ hl)
 rw[Nat.sub_mul] at hx
 have:=Nat.mul_le_mul_right H.totalDegree hh
 omega
include E in
theorem extract(hH:H≠0)(hu:Raw.index H=7)
  (ht:altitude 132145 H≤j)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (h:∀n,3≤n→n≤7→ Split H.totalDegree j Δ ζ n):
  178295*(∑i,μ i)≤262144*(46150-Δ)+262144*altitude 132145 H ∨
  ∃P:Scalar7109.Discs.Biv k,Irreducible P∧P.natDegree=1 ∧
   262144*(height 132145 P+ζ)≤178295*(∑i,agree (grid ρ) (word ρ fam) P i):=by
 obtain⟨ν,hν,hw,hf,hn,hn',hmin⟩:=exists_minimal hH hu
 obtain⟨a,v,p,o,f,g,w,c,d,hp,hd,hc,h₁,h₂⟩:=h _ hn hn'
 by_cases hok:Hexa18.Line (grid ρ) (word ρ fam) 132145 a v p o f g w c (fiber H ν)
 · exact .inl (h₁ _ _ (altitude_degree 132145 hH) ht
    (sixPay (E:=E) hν hw hf hu hn hn' hmin hm hp hd hok hc))
 obtain⟨Q,hQ,hq,hcost⟩:=marked_fail hok
 rw[zero_add] at hcost
 have hminQ:=height_floor hQ.ne_zero 132145
 rw[hq,mul_one] at hminQ
 exact .inr ⟨Q,hQ,hq,h₂ _ _ hminQ hcost⟩
private theorem light_fit{b L L₀ s U:ℕ}
  (hx:L₀+h*b≤L+1074*b)(hs:178295*s≤262144*(46150-Δ)+262144*L₀):
  (thin_rule Δ).Holds b L h 0 s U:=by
 simp only[Rule.Holds,thin_rule]
 constructor<;>omega
private theorem tag_fit{b L s U:ℕ}
  (hx:s≤262144*(b+7))(hg:262144*(n+ζ)≤178295*U):
  (tag_rule b ζ).Holds b L h n s U:=by
 simp only[Rule.Holds,tag_rule]
 constructor<;>omega
theorem settle_motion(hl:Reach18.High b 7 (unit18*q) j)
  (hb₁:8≤b)(hb₂:b≤39)
  (h:∀n,3≤n→n≤7→ Split b j Δ ζ n)
  (h₀:FullScope b 7 (unit18*q) 0 (132024*b) j 0 0 (thin_rule Δ))
  (h₁:FullScope b 7 (unit18*q) 1 (132024*b) j 132145 (178295-ζ) (tag_rule b ζ)):
  Bound18 b 7 q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g pkt r hb hu
 subst b
 obtain⟨_,_,_,_,_,c,hc₁,hc₂⟩:=pkt.chord
 obtain⟨D,T,τ⟩:=nau9 ρ c hc₁ hc₂
 obtain⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 obtain⟨δ₀,hd⟩:=Deck.has_shift hφ hf g.d
 have hj:=hl.bound
 obtain⟨s,hs⟩:=hl.high
 have hq:=hl.tall
 rw[←hu] at hs hq
 have ht:=Nat.le_of_lt_succ (High18.upper r.toAtom r.full g
  (pkt.widebox r.toAtom) pkt.fits r.large hq hs)
 have hfloor:=τ.floor
 have htight:=τ.tight
 have hlow:=altitude_degree (131071+D.natDegree) r.prime.ne_zero
 have hle:=(Nat.mul_le_mul_right H.totalDegree
  (show 132024≤131071+D.natDegree by omega)).trans hlow
 have hhi:=(altitude_mono (show 131071+D.natDegree≤132145 by omega) H).trans ht
 choose μ hm using fun i=>precision_exists r.toAtom (grid ρ i) (word ρ fam i)
 have hplans {m n:ℕ} {χ:I→ℕ} (hχ:∀i,χ i≤m) (hmark:Mark ρ fam χ n)
   (hp:Plans H.totalDegree 7 (unit18*q) (altitude (131071+D.natDegree) H)
    D.natDegree n (∑i,μ i) (∑i,χ i) m):False:=by
  rw[←hu] at hp
  exact plans_forbid τ r g hφ hf hd hb₁ hb₂ (by omega) (by omega) hm hχ hmark hp hj hhi
 rcases extract (E:=E) r.prime.ne_zero hu ht hm h with hcut|⟨P,hP,hdeg,hgain⟩
 · refine hplans (m:=0) (fun _=>le_rfl) (unmarked ρ fam)
    (h₀ _ _ _ _ _ hfloor htight hle hhi le_rfl le_rfl hlow ?_)
   exact light_fit (shift_height htight H) hcut
 have hmin:=height_floor hP.ne_zero 132145
 rw[hdeg,mul_one] at hmin
 have hmax:=agree_total_le IRSProfile.card_index hP hdeg (grid ρ) (word ρ fam)
 have hsum: ∑i,μ i≤262144*(H.totalDegree+7):=by
  refine(sum_le_sum (s:=univ) (fun i _=>contact_bound r.toAtom (hm i).divides)).trans ?_
  rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,hu]
 refine hplans (agree_le hP hdeg _ _) (linear_mark hP hdeg pkt.fits ρ)
  (h₁ _ _ _ _ _ hfloor htight hle hhi hmin (by omega) hlow ?_)
 exact tag_fit hsum hgain
end Aster71.Contact.FluxSeven18
end
end
