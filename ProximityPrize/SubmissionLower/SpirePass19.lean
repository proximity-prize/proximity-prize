import ProximityPrize.SubmissionLower.BrVault19
import ProximityPrize.SubmissionLower.CrossJetPrice19
import ProximityPrize.SubmissionLower.HarvestFive18
import ProximityPrize.SubmissionLower.BrInvoice19
import ProximityPrize.SubmissionLower.FieldPairs18
import ProximityPrize.SubmissionLower.MicroPairs18
import ProximityPrize.SubmissionLower.SingleMiddle19
import ProximityPrize.SubmissionLower.GableCheck19
import ProximityPrize.SubmissionLower.CoinInvoice19
import ProximityPrize.SubmissionLower.AngularTier18
import ProximityPrize.SubmissionLower.BoxCut22v8x19
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Broad19.Jet
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {u b j q n d a r p w c:ℕ}
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=u):
  ∃ν:Shape,ν 0=0∧ord ν=u∧fiber H ν≠0 ∧
   (u+2)/3≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧minOrder H u ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=u:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=u)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>Harvest.size (Harvest.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=Harvest.size (Harvest.pos y):=by
  simp[deg_eq,Harvest.size,Harvest.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ord_eq] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H u (Harvest.size (Harvest.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 have hc:y 3≤H.degreeOf 3:=MvPolynomial.degreeOf_le_iff.mp le_rfl y hy
 rw[ord_eq] at hv
 have hm:y.degree≤H.totalDegree:=MvPolynomial.le_totalDegree hy
 rw[deg_eq] at hm
 refine⟨?_,?_,?_,hr⟩<;>simp only[Harvest.size,Harvest.pos]<;>omega
open Harvest (charge)
open BoxOrder19 (norm)
def bar(b u n a r p o f g w c:ℕ):AffineBar:=
 ⟨norm a r p o f g,(r*charge u n 1 1+p*charge u n 2 1+o*charge u n 1 2+f*charge u n 3 1+g*charge u n 1 3)*262144+w*(132178*b),w,
  norm a r p o f g*n*262144+c*(b-n)⟩
def Handles(ρ:K →+* k)(fam:Family)(H:Form k)(μ:I→ℕ)(u:ℕ)(ν:Shape):Prop:=
 ∀{d a r p o f g w c:ℕ},Hexa18.Net 132178 d a r p o f g w c →
  H.totalDegree≤d+ν.degree →
  Hexa18.Line (grid ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν) →
  w*132178≤c→(bar H.totalDegree u ν.degree a r p o f g w c).Pays (altitude 132178 H) (∑i,μ i)
include E in
theorem basis(hh:H≠0)(hy:Raw.index H=u)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  ∃ν:Shape,(u+2)/3≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧Handles ρ fam H μ u ν:=by
 obtain⟨ν,hν,hw,hf,hn,hn',hb,hmin⟩:=exists_minimal hh hy
 refine⟨ν,hn,hn',hb,?_⟩
 intro d a r p o f g w c h hd hl hc
 have hx (i:I):=Harvest.jet_local hν hw hy (fiber_coeff H ν) hf hn' hmin (hm i)
 have htwo:(3*charge u ν.degree 1 1+2)/3=charge u ν.degree 1 1:=by omega
 have hh:LocalLaw (grid ρ) (word ρ fam) μ H ν (3*charge u ν.degree 1 1):=by
  intro i
  rw[htwo]
  exact⟨(hx i).1,(hx i).2.1⟩
 have ht:=Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc hh
  (fun i=>(hx i).2.2.1) (fun i=>(hx i).2.2.2.1)
  (fun i=>(hx i).2.2.2.2.1) (fun i=>(hx i).2.2.2.2.2)
 simpa only[bar,AffineBar.Pays,BoxOrder19.norm,htwo,add_assoc] using ht
end Aster71.Contact.Broad19.Jet
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
def lift(a:k):A k:=Polynomial.C (Polynomial.C a)
def core(a b c d:k):A k:=
 lift a*Polynomial.X^2 +
 lift b*(baseX*(1-baseX)*Polynomial.X) +
 lift c*(baseX^2*W) +
 lift d*(Polynomial.X*W)
private theorem core_form(a b c d:k):
  core a b c d =
   Polynomial.C (Polynomial.C (a+d))*Polynomial.X^2 +
   Polynomial.C (Polynomial.C d +
    Polynomial.C (b-2*d)*Polynomial.X^1 +
    Polynomial.C (c-b)*Polynomial.X^2)*Polynomial.X^1 +
   Polynomial.C (Polynomial.C c*Polynomial.X^2 +
    Polynomial.C (-2*c)*Polynomial.X^3)*Polynomial.X^0:=by
 unfold core lift baseX W L
 simp only[map_add,map_sub,map_neg,map_ofNat,map_mul,map_pow,map_one]
 ring
theorem core_zero(ht:(2:k)≠0){a b c d:k}(h:Small 2 (core a b c d)):
  core a b c d=0:=by
 have h₂:=h 2 0 (by decide)
 have h₁:=h 1 1 (by decide)
 have h₀:=h 1 2 (by decide)
 have hc:=h 0 3 (by decide)
 simp only[core_form,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero,
  if_pos,if_neg,reduceCtorEq] at h₂ h₁ h₀ hc
 norm_num at h₂ h₁ h₀ hc
 have hc':c=0:=by
  exact hc.resolve_left ht
 have hb':b=0:=by rw[hc'] at h₀;simpa using h₀
 have hd':d=0:=by
  rw[hb'] at h₁
  exact(mul_eq_zero.mp (by simpa using h₁:2*d=0)).resolve_left ht
 have ha':a=0:=by rw[hd'] at h₂;simpa using h₂
 simp[core,lift,ha',hb',hc',hd']
def fringe(k:Type)[Field k](r:ℕ):Submodule k (A k) where
 carrier:={P | ∃a b c d:k,P=Polynomial.X^r*core a b c d}
 zero_mem':=by
  refine⟨0,0,0,0,?_⟩
  simp[core,lift]
 add_mem':=by
  rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,h,rfl⟩
  refine⟨a+e,b+f,c+g,d+h,?_⟩
  unfold core lift
  simp only[map_add]
  ring
 smul_mem':=by
  rintro v _ ⟨a,b,c,d,rfl⟩
  refine⟨v*a,v*b,v*c,v*d,?_⟩
  rw[smul_C]
  unfold core lift
  simp only[map_mul]
  ring
theorem fringe_zero(ht:(2:k)≠0){r:ℕ}{P:A k}(hs:Small (2*r+2) P)
  (he:P∈fringe k r):P=0:=by
 obtain⟨a,b,c,d,rfl⟩:=he
 have hc:Small 2 (core a b c d):=by
  intro i j ht
  have hh:=hs (i+r) j (by omega)
  rwa[coeff_X_pow_mul] at hh
 rw[core_zero ht hc,mul_zero]
end Aster71.Contact.Harvest.CrossJet19.Corner
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
variable{r u n l:ℕ}{z:Tag}
def mono(z:Tag):A k:=baseX^z.b*Polynomial.X^z.c*(1-baseX)^z.j*W^z.l
def revTag(z:Tag):Tag:=⟨z.i,z.j,z.l,z.a,z.b,z.c⟩
theorem edge(hw:z.w=3*r+7)(hn:z.n≤r+2)(hl:z.r≤1):mono z∈fringe k r:=by
 have he:
   (z.b=0∧z.c=r+2∧z.j=0∧z.l=0)∨(z.b=1∧z.c=r+1∧z.j=1∧z.l=0) ∨
   (z.b=2∧z.c=r∧z.j=0∧z.l=1)∨(z.b=0∧z.c=r+1∧z.j=0∧z.l=1):=by
  simp only[Tag.w,Tag.r,Tag.n] at hw hn hl
  omega
 unfold mono
 rcases he with ⟨hb,hc,hj,hd⟩|⟨hb,hc,hj,hd⟩|⟨hb,hc,hj,hd⟩|⟨hb,hc,hj,hd⟩
 · refine⟨1,0,0,0,?_⟩
   simp only[hb,hc,hj,hd,core,lift,map_one,map_zero,pow_succ,pow_zero]
   ring
 · refine⟨0,1,0,0,?_⟩
   simp only[hb,hc,hj,hd,core,lift,map_one,map_zero,pow_succ,pow_zero]
   ring
 · refine⟨0,0,1,0,?_⟩
   simp only[hb,hc,hj,hd,core,lift,map_one,map_zero,pow_succ,pow_zero]
   ring
 · refine⟨0,0,0,1,?_⟩
   simp only[hb,hc,hj,hd,core,lift,map_one,map_zero,pow_succ,pow_zero]
   ring
private theorem swap_mono(z:Tag):swap (mono z:A k)=mono (revTag z):=by
 simp only[mono,revTag,map_mul,map_pow,map_sub,map_one,swap_X,swap_W,swap_Y,sub_sub_cancel]
 ring
private theorem sign(z:Tag):(image z:A k) =
  ((-1:k)^(z.a+z.b+z.c+z.i+z.l))•mono z:=by
 rw[smul_C]
 simp only[image,mono,pow_add,map_pow,map_mul,map_neg,map_one,
  neg_eq_neg_one_mul (baseX:A k),neg_eq_neg_one_mul (W:A k),
  neg_eq_neg_one_mul (Polynomial.X:A k),mul_pow]
 ring
def perm:A k →ₗ[k] A k where
 toFun:=swap
 map_add':=map_add _
 map_smul':=by
  intro r x
  change swap (r•x)=r•swap x
  rw[smul_C,smul_C,map_mul,swap_C,rev_C]
theorem edge_left(hw:z.w=3*r+7)(hn:z.n≤r+2)(hl:z.r≤1):
  image z∈fringe k r:=by
 rw[sign]
 exact(fringe k r).smul_mem _ (edge hw hn hl)
theorem edge_right(hw:z.w=3*r+7)(hn:z.n≤1)(hl:z.r≤r+2):
  swap (image z)∈fringe k r:=by
 change perm (image z)∈fringe k r
 rw[sign,map_smul]
 refine(fringe k r).smul_mem _ ?_
 change swap (mono z)∈fringe k r
 rw[swap_mono]
 exact edge (by simp only[revTag,Tag.w] at *;omega) hl hn
theorem select(r:ℕ)(ht:(2:k)≠0):∃f:A k →ₗ[k] A k,
  (∀P,Small (2*r+2) P→f P=P)∧(∀P,P∈fringe k r→f P=0):=by
 let V:=lowSpace k (2*r+2)
 let M:=fringe k r
 let g:V →ₗ[k] A k ⧸ M:=M.mkQ.comp V.subtype
 have hg₀:LinearMap.ker g= ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro y hy
  have hz:M.mkQ y=0:=hy
  have he:(y:A k)∈fringe k r:=(Submodule.Quotient.mk_eq_zero M).mp hz
  apply(Submodule.mem_bot k).mpr
  apply Subtype.ext
  exact fringe_zero ht y.2 he
 obtain⟨g',hr⟩:=LinearMap.exists_leftInverse_of_injective (K:=k) (V:=↥V) (V':=A k ⧸ M) g hg₀
 refine⟨V.subtype.comp (g'.comp M.mkQ),?_,?_⟩
 · intro P hP
   have hx:=LinearMap.ext_iff.mp hr (⟨P,hP⟩:V)
   exact congrArg (fun x:V=>(x:A k)) hx
 intro P hP
 have hx:M.mkQ P=0:=(Submodule.Quotient.mk_eq_zero M).mpr hP
 rw[LinearMap.comp_apply,LinearMap.comp_apply,hx,map_zero,map_zero]
def raiseGain(u n l:ℕ):ℕ:=
 if u=3*(u/3)+1∧2≤u/3∧n=u/3+3∧(l=1∨l=u/3) then
  if l=1 then u/3+1 else 2
 else gain u n l
theorem refine_advice{u n l:ℕ}(ht:(2:k)≠0)(hn:n≤u):
  ∃f:A k →ₗ[k] A k,(∀P,Small (u-n) P→f P=P) ∧
   ∀z:Tag,z.good u l→z.n<raiseGain u n l→f (image z)=0:=by
 by_cases h:u=3*(u/3)+1∧2≤u/3∧n=u/3+3∧(l=1∨l=u/3)
 · let r:=u/3-2
   have hu:u=3*r+7:=by unfold r;omega
   have hw:u-n=2*r+2:=by unfold r;omega
   obtain⟨f,hf,hg⟩:=select r ht
   by_cases he:l=1
   · refine⟨f,by rwa[hw],?_⟩
     intro z hz hz'
     rw[raiseGain,if_pos h,if_pos he] at hz'
     exact hg _ (edge_left (hz.1.trans hu) (by unfold r;omega) (hz.2.1.trans he.le))
   refine⟨perm.comp (f.comp perm),?_,?_⟩
   · intro P hP
     change swap (f (swap P))=P
     rw[hw] at hP
     rw[hf _ (hP.swap_small ht),swap_swap]
   intro z hz hz'
   rw[raiseGain,if_pos h,if_neg he] at hz'
   change swap (f (swap (image z)))=0
   rw[hg _ (edge_right (hz.1.trans hu) (by omega) (by have:=hz.2.1;unfold r;omega)),map_zero]
 simpa only[raiseGain,if_neg h] using advice (l:=l) ht hn
end Aster71.Contact.Harvest.CrossJet19.Corner
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
variable{u n l:ℕ}{v:Tri}{f:A k →ₗ[k] A k}
theorem guide_raise(hf:∀z:Tag,z.good u l→z.n<raiseGain u n l→f (image z)=0)
  (hv:wt v=u)(z:Tag)(hz:z.good u l)(hg:u-raiseGain u n l<z.p):
  guide v f z.val=0:=by
 have hg':z.n<raiseGain u n l:=by
  have hw:=hz.1
  unfold Tag.n
  unfold Tag.w at hw
  unfold Tag.p at hg
  omega
 rw[guide_apply,hv,←hz.1,(peak_tag z).2,hf z hz hg']
 simp
private def labels(u l w:ℕ):Finset Tag:=
 let I:=range (u+1)
 (((I ×ˢ I ×ˢ I) ×ˢ (I ×ˢ I ×ˢ I)).image fun z=>
  (⟨z.1.1,z.1.2.1,z.1.2.2,z.2.1,z.2.2.1,z.2.2.2⟩:Tag)).filter
   (fun z=>z.good u l∧z.p≤w)
private theorem in_labels{u l w:ℕ}{z:Tag}:z∈labels u l w↔z.good u l∧z.p≤w:=by
 rw[labels,mem_filter]
 refine⟨And.right,fun hz=>⟨?_,hz⟩⟩
 refine mem_image.mpr ⟨((z.a,z.b,z.c),(z.i,z.j,z.l)),?_,rfl⟩
 have hw:=hz.1.1
 unfold Tag.w at hw
 simp only[mem_product,mem_range]
 omega
theorem recover_raise{p:ℕ} [Fact (Nat.Prime p)](ht:(2:ZMod p)≠0)
  (l:ℕ)(hv:wt v=u)(hn:n≤u):
  ∃f:Tri→ℤ,(∀y,u-raiseGain u n l<wt y→f y=0) ∧
   ∀x,wt x≤u→u≤wt x+l→(wt x=u→n≤size x) →
    (moment x f:ZMod p)=if x=v then 1 else 0:=by
 obtain⟨g,hg₀,hg₁⟩:=refine_advice (l:=l) ht hn
 let D:=guide v g
 obtain⟨F,hF,h₀,h₁⟩:=trim (u:=u) (k:=l) (w:=u-raiseGain u n l)
  (fun z=>((D z.val).val:ℤ)) (labels u l (u-raiseGain u n l))
  (fun z hz=>(in_labels.mp hz).1) (fun z hz=>(in_labels.mp hz).2)
 let F':S →+ ZMod p:=(Int.castRingHom (ZMod p)).toAddMonoidHom.comp F
 have he:∀z:Tag,z.good u l→F' z.val=D z.val:=by
  intro z hz
  change (F z.val:ZMod p)=D z.val
  by_cases h:z.p≤u-raiseGain u n l
  · rw[h₁ z (in_labels.mpr ⟨hz,h⟩),Int.cast_natCast,ZMod.natCast_zmod_val]
  have h':=lt_of_not_ge h
  rw[h₀ z h',Int.cast_zero]
  exact(guide_raise hg₁ hv z hz h').symm
 refine⟨fun y=>F (sample y),hF,?_⟩
 intro x hx hl hs
 rw[←raw_moment]
 exact(raw_ext he x hx hl).trans (guide_low hg₀ hv x hx hs)
end Aster71.Contact.Harvest.CrossJet19.Corner
end
end
section
/-! Use the Harvest18 and HarvestStep18 probe of the scalar Taylor coefficients at every
positive weight. The integral normal form replaces the moment tables.
The six local orders are those of SevenDisc18 and SixEnergy18. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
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
variable{n:ℕ}
open CrossJet19.Corner
def sweepUp(u n c d:ℕ):ℕ→ℕ
 | 0=>c*raiseGain u n 0
 | j+1=>min (sweepUp u n c d j) (c*raiseGain u n (j+1)+d*(j+1))
def chargeUp(u n c d:ℕ):=sweepUp u n c d u
private theorem sweepUp_le{c d z i:ℕ}(hi:z≤ i):
  sweepUp u n c d i≤c*raiseGain u n z+d*z:=by
 induction i with
 | zero=>
  obtain rfl:z=0:=by omega
  simp[sweepUp]
 | succ i ih=>
  rw[sweepUp]
  by_cases h:z≤ i
  · exact(min_le_left ..).trans (ih h)
  obtain rfl:z=i+1:=by omega
  exact min_le_right ..
theorem chargeUp_le(hn:n≤u)(c d z:ℕ):
  chargeUp u n c d≤c*raiseGain u n z+d*z:=by
 by_cases h:z≤u
 · exact sweepUp_le h
 have hr:=sweepUp_le (u:=u) (n:=n) (c:=c) (d:=d) (le_refl u)
 have hg:raiseGain u n u=0:=by unfold raiseGain;split<;>first | omega | (unfold gain;omega) | (split<;>omega)
 rw[hg,mul_zero,zero_add] at hr
 exact hr.trans ((Nat.mul_le_mul_left d (le_of_not_ge h)).trans (Nat.le_add_left ..))
theorem lift_single[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hn:n≤u)(hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+raiseGain u n z≤ν.degree+z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 letI:Fact (Nat.Prime 2130706433):=CharP.char_is_prime_of_pos k 2130706433
 have ht:(2:ZMod 2130706433)≠0:=by decide
 obtain⟨f,hf,hf'⟩:=recover_raise ht z h₀ hn
 have hv:∀x,wt x≤u→u≤wt x+z→(wt x=u→n≤size x) →
   (moment x f:Polynomial k)=if x=pos ν then 1 else 0:=by
  intro x hx he hn
  have hq:=congrArg (ZMod.castHom (dvd_refl 2130706433) (Polynomial k)) (hf' x hx he hn)
  simpa only[map_intCast,apply_ite,map_one,map_zero] using hq
 have h₁:=jet_diff hν h₀ he' hg hG hv hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-raiseGain u n z)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+raiseGain u n z≤ν.degree+z+j
 have hx:raiseGain u n z≤u:=by unfold raiseGain;split<;>first | omega | (unfold gain;omega) | (split<;>omega)
 omega
open Scalar7109.Discs Disc18.Triad18 Disc18.Hexa18
theorem lift_local[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hn:n≤u)(hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hm:Precision α β H m):
  m≤ν.degree+level α β 1 h∧m+chargeUp u n 1 1≤ν.degree+level α β 2 h ∧
  2*m+chargeUp u n 2 1≤2*ν.degree+mid α β h ∧
  m+chargeUp u n 1 2≤ν.degree+level α β 3 h∧3*m+chargeUp u n 3 1≤3*ν.degree+narrow α β h ∧
  m+chargeUp u n 1 3≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=attained hne α β 1
   rw[hh]
   have h₁:=lift_single hν hw hH he hn hmin hm hj
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 2
   rw[hh]
   have h₁:=lift_single hν hw hH he hn hmin hm hj
   have h₂:=chargeUp_le hn 1 1 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=mid_attain hne α β
   rw[hh]
   have h₁:=lift_single hν hw hH he hn hmin hm hj
   have h₂:=chargeUp_le hn 2 1 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 3
   rw[hh]
   have h₁:=lift_single hν hw hH he hn hmin hm hj
   have h₂:=chargeUp_le hn 1 2 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=narrow_attain hne α β
   rw[hh]
   have h₁:=lift_single hν hw hH he hn hmin hm hj
   have h₂:=chargeUp_le hn 3 1 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 4
   rw[hh]
   have h₁:=lift_single hν hw hH he hn hmin hm hj
   have h₂:=chargeUp_le hn 1 3 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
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
namespace Aster71.Contact.Broad19.Tall
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {u b j q n d a r p w c:ℕ}
open Harvest (chargeUp)
open BoxOrder19 (norm)
def bar(b u n a r p o f g w c:ℕ):AffineBar:=
 ⟨norm a r p o f g,(r*chargeUp u n 1 1+p*chargeUp u n 2 1+o*chargeUp u n 1 2+f*chargeUp u n 3 1+g*chargeUp u n 1 3)*262144+w*(132178*b),w,
  norm a r p o f g*n*262144+c*(b-n)⟩
def Handles(ρ:K →+* k)(fam:Family)(H:Form k)(μ:I→ℕ)(u:ℕ)(ν:Shape):Prop:=
 ∀{d a r p o f g w c:ℕ},Hexa18.Net 132178 d a r p o f g w c →
  H.totalDegree≤d+ν.degree →
  Hexa18.Line (grid ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν) →
  w*132178≤c→(bar H.totalDegree u ν.degree a r p o f g w c).Pays (altitude 132178 H) (∑i,μ i)
include E in
theorem basis(hh:H≠0)(hy:Raw.index H=u)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  ∃ν:Shape,(u+2)/3≤ν.degree∧ν.degree≤u∧ν.degree≤H.totalDegree∧Handles ρ fam H μ u ν:=by
 obtain⟨ν,hν,hw,hf,hn,hn',hb,hmin⟩:=Jet.exists_minimal hh hy
 refine⟨ν,hn,hn',hb,?_⟩
 intro d a r p o f g w c h hd hl hc
 have hx (i:I):=Harvest.lift_local hν hw hy (fiber_coeff H ν) hf hn' hmin (hm i)
 have htwo:(3*chargeUp u ν.degree 1 1+2)/3=chargeUp u ν.degree 1 1:=by omega
 have hh:LocalLaw (grid ρ) (word ρ fam) μ H ν (3*chargeUp u ν.degree 1 1):=by
  intro i
  rw[htwo]
  exact⟨(hx i).1,(hx i).2.1⟩
 have ht:=Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc hh
  (fun i=>(hx i).2.2.1) (fun i=>(hx i).2.2.2.1)
  (fun i=>(hx i).2.2.2.2.1) (fun i=>(hx i).2.2.2.2.2)
 simpa only[bar,AffineBar.Pays,BoxOrder19.norm,htwo,add_assoc] using ht
end Aster71.Contact.Broad19.Tall
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.Rack19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open Broad19.Tall
open BoxOrder19 (norm)
open scoped Classical Pointwise
variable{k:Type} [Field k][CharP k 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{μ:I→ℕ}
 {u b n m j a r p o f g w c L S:ℕ}
def Linear(ρ:K →+* k)(fam:Family)(m:ℕ):Prop:=
 ∀P:Scalar7109.Discs.Biv k,Irreducible P→ P.natDegree=1 →
  178286*(∑i,Scalar7109.Discs.level (grid ρ i) (word ρ fam i) 2 P) ≤
   262144*(height 132178 P+m)
theorem Linear.line(h:Linear ρ fam m)(P:Scalar7109.Discs.Biv k)
  (hw:norm a r p o f g*262144≤178286*w)
  (hc:norm a r p o f g*262144*(132178+m)≤178286*c):
  Hexa18.Line (grid ρ) (word ρ fam) 132178 a r p o f g w c P:=by
 intro Q _ hQ hd
 have hq:=height_floor hQ.ne_zero 132178
 rw[hd,mul_one] at hq
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hq
 unfold dues
 simp only[zero_mul,zero_add, ←mul_sum]
 change norm a r p o f g*_+_≤_
 rw[he,mul_add]
 apply le_of_mul_le_mul_left _ (show 0<178286 by decide)
 have h₀:=Nat.mul_le_mul_left (norm a r p o f g) (h Q hQ hd)
 rw[he,add_right_comm 132178 e,mul_add,mul_add, ←mul_assoc,mul_comm _ 178286,
  mul_assoc, ←mul_assoc _ _ (132178+m), ←mul_assoc _ _ e] at h₀
 have h₁:=Nat.mul_le_mul_right e hw
 rw[mul_assoc 178286] at h₁
 rw[mul_add,mul_add,mul_add]
 omega
def Slopes(b u n m L S:ℕ):Prop:=
 ∀{d a r p o f g w c:ℕ},Hexa18.Net 132178 d a r p o f g w c →
  b≤d+n→w*132178≤c→norm a r p o f g*262144≤178286*w →
  norm a r p o f g*262144*(132178+m)≤178286*c →
  (bar b u n a r p o f g w c).Pays L S
theorem Slopes.raise(h:Slopes b u n m L S)(hm:m≤j):Slopes b u n j L S:=by
 intro d a r p o f g w c hnet hb hc hw hm'
 exact h hnet hb hc hw ((Nat.mul_le_mul_left _ (Nat.add_le_add_left hm _)).trans hm')
theorem slopes(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
  (hh:H≠0)(hb:H.totalDegree=b)(hu:Raw.index H=u)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))(hl:Linear ρ fam m):
  ∃n,(u+2)/3≤n∧n≤u∧n≤b∧Slopes b u n m (altitude 132178 H) (∑i,μ i):=by
 subst b
 obtain⟨ν,h₁,h₂,h₃,h₄⟩:=basis (E:=E) hh hu hm
 refine⟨ν.degree,h₁,h₂,h₃,?_⟩
 intro d a r p o f g w c hnet hd hc hw hx
 exact h₄ hnet hd (hl.line _ hw hx) hc
end Aster71.Contact.Rack19
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
namespace Aster71.Contact.Rack19
open Finset Disc18 Hexa18
def Triple(d a r p w c u t v z:ℕ):Prop:=
 0<z∧u*(2*d-2)+t*d≤z*w ∧
 u*(132178*d*(d-1))+t*(d*132178)+262144*v≤z*(c*d) ∧
 ∀x∈range (d+1), ∀y∈range (d+1),x≤y→y≤2*x →
  ∀q∈Icc (x+y) (min (3*x) (2*y)),
  z*(a*x+r*y+p*q)≤u*Triad18.density x y q+t*(if y=d then x else 0)+v
instance (d a r p w c u t v z:ℕ):Decidable (Triple d a r p w c u t v z):=by
 unfold Triple
 infer_instance
theorem Triple.pitch{d a r p w c u t v z:ℕ}(h:Triple d a r p w c u t v z):
  Pitch 132178 d a r p 0 0 0 w c u t v z:=by
 refine⟨h.1,h.2.1,h.2.2.1,?_⟩
 intro x hx y hy hxy hyx q hq j hj s _ l hl
 have hs:Triad18.density x y q≤Hexa18.density x y q j s l:=by
  unfold Hexa18.density
  omega
 have ht:(if y=d then x else 0)≤(if l=d then x else 0):=by
  have:=(mem_Icc.mp hj).1
  have ht:=(mem_Icc.mp hl)
  split<;>split<;>omega
 simp only[zero_mul,add_zero]
 exact(h.2.2.2 x hx y hy hxy hyx q hq).trans
  (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left u hs)
   (Nat.mul_le_mul_left t ht)) _)
end Aster71.Contact.Rack19
end
section
/-! The six local estimates at all weights. No degree condition
on the last coordinate is needed. A 'Goal' is an arbitrary payment condition
indexed by (L,h,x,s,U,r) where x is the height of an optional linear mark.
The unmarked case is available directly through upper. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise


namespace Broad19.Jet


open Scalar7109.Discs DiscMark18
variable {k : Type} [Field k] [CharP k 2130706433] {ρ : K →+* k} {fam : Family} {H : Form k}
  {b u W d i j n a r p o f g w c L h t m s : ℕ}

structure Tariff where
  dim : ℕ
  a : ℕ
  r : ℕ
  p : ℕ
  o : ℕ
  f : ℕ
  g : ℕ
  w : ℕ
  c : ℕ

namespace Tariff
variable {v : Tariff}
structure Valid (b n : ℕ) (v : Tariff) : Prop where
  net : Hexa18.Net 132178 v.dim v.a v.r v.p v.o v.f v.g v.w v.c
  fits : b ≤ v.dim+n
  scale : BoxOrder19.norm v.a v.r v.p v.o v.f v.g=10000
  height : v.w*132178≤v.c

def Cap (ρ : K →+* k) (fam : Family) (P : Scalar7109.Discs.Biv k) (v : Tariff) : Prop :=
  LineCap (grid ρ) (word ρ fam) 132178 0 10000 v.w v.c P

def base (b u n : ℕ) (v : Tariff) := bar b u n v.a v.r v.p v.o v.f v.g v.w v.c

def rule (b u n c w : ℕ) (v : Tariff) : Rule :=
  ⟨10000,(v.base b u n).h,(v.base b u n).f,(v.base b u n).g,c,w⟩

def Price (b u n L h s : ℕ) (v : Tariff) : Prop :=
  10000*s+((v.base b u n).h+(v.base b u n).f*(h*b)) ≤
   (v.base b u n).g+(v.base b u n).f*(L+1107*b)

theorem scale_base (hv : v.Valid b n) : (v.base b u n).c=10000 := by
  exact hv.scale

theorem apply_cost {ν : Shape} {μ : I → ℕ} (hcost : Handles ρ fam H μ u ν)
    (hh : h≤1107) (hv : v.Valid H.totalDegree ν.degree)
    (hc : v.Cap ρ fam (fiber H ν)) :
    v.Price H.totalDegree u ν.degree (altitude (131071+h) H) h (∑ i, μ i) := by
  have hline : Hexa18.Line (grid ρ) (word ρ fam) 132178 v.a v.r v.p v.o v.f v.g v.w v.c
      (fiber H ν) := by
    unfold Hexa18.Line
    change LineCap _ _ _ 0 (BoxOrder19.norm _ _ _ _ _ _) _ _ _
    rw [hv.scale]
    exact hc
  have hu : (v.base H.totalDegree u ν.degree).Pays (altitude 132178 H) (∑ i, μ i) :=
    hcost hv.net hv.fits hline hv.height
  unfold AffineBar.Pays at hu
  rw [scale_base hv] at hu
  have hd := Nat.mul_le_mul_left (v.base H.totalDegree u ν.degree).f (pole_gap H hh)
  rw [Nat.mul_add,Nat.mul_add] at hd
  unfold Price
  rw [Nat.mul_add _ (altitude _ _)]
  omega
end Tariff

variable {v v' : Tariff}
def Desk (ρ : K →+* k) (fam : Family) (P : Scalar7109.Discs.Biv k)
    (b u n L h s : ℕ) : Prop :=
  ∀ v : Tariff, v.Valid b n → v.Cap ρ fam P → v.Price b u n L h s


theorem upper {E : Type} [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP E 2130706433]
    {μ : I → ℕ} (hh : H≠0) (hx : Raw.index H=u)
    (hm : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (ht : h≤1107) :
    ∃ n : ℕ, (u+2)/3≤n ∧ n≤u ∧ n≤H.totalDegree ∧
      ∃ P : Scalar7109.Discs.Biv k, Desk ρ fam P H.totalDegree u n
         (altitude (131071+h) H) h (∑ i,μ i) := by
  obtain ⟨ν,hn,hn',h₀,hc⟩ := basis (E:=E) hh hx hm
  exact ⟨_,hn,hn',h₀,fiber H ν,fun _ hv hl => Tariff.apply_cost hc ht hv hl⟩

theorem Desk.basic {P : Scalar7109.Discs.Biv k}
    (hp : Desk ρ fam P b u n L h s) (fit : Fits fam 132178)
    (hv : v.Valid b n) (hw : 10000≤v.w) (hc : 10000*(262144-178286+132178)≤v.c) :
    v.Price b u n L h s := by
  exact hp v hv ((BoxTiny19.fits_data ρ fit).lineCap (grid_inj ρ) IRSProfile.card_index
    (by rwa [zero_add]) (by rwa [zero_add]) P)

theorem Desk.marked {P : Scalar7109.Discs.Biv k}
    (hp : Desk ρ fam P b u n L h s) (fit : Fits fam 132178)
    (hv : v.Valid b n) :
    v.Price b u n L h s ∨
      ∃ (x : ℕ) (χ : I → ℕ), 132178≤x ∧ (∀ i,χ i≤1) ∧ Mark ρ fam χ x ∧
        v.c+v.w*x < 10000*(∑ i,χ i)+v.w*132178 ∧ (∑ i,χ i)≤262144 := by
  by_cases hcap : v.Cap ρ fam P
  · exact .inl (hp v hv hcap)
  obtain ⟨Q,hQ,hg,hr⟩ := marked_fail hcap
  rw [Nat.zero_add] at hr
  have ho : 132178≤height 132178 Q := by
    simpa only [hg,mul_one] using height_floor hQ.ne_zero 132178
  refine .inr ⟨_,_,ho,agree_le hQ hg _ _,linear_mark hQ hg fit ρ,?_,
    agree_total_le IRSProfile.card_index hQ hg (grid ρ) (word ρ fam)⟩
  exact lt_of_eq_of_lt (Nat.add_comm ..) hr

abbrev Goal := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
variable {policy : Goal}
def Window (policy : Goal) (b u W r i j m n : ℕ) (z : Rule) :=
  Range b i j m n z (fun L h x s U => policy L h x s U r)

def Stock (policy : Goal) {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (b u W L h s : ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ Mark ρ fam χ n ∧
    policy L h n s (∑ i, χ i) r

def Low (policy : Goal) (b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : Form k) (h : ℕ) (μ : I → ℕ),
    Atom F H → Fits fam 132178 → H.totalDegree=b → Raw.index H=u →
    (∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) →
    924 ≤ h → h ≤ 1107 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    Stock policy ρ fam b u W (altitude (131071+h) H) h (∑ i, μ i)



def Start (policy : Goal) (b u W i j n : ℕ) (v : Tariff) : Prop :=
  ∀ (k : Type) [Field k] [CharP k 2130706433] (ρ : K →+* k) (fam : Family)
    (P : Scalar7109.Discs.Biv k) (L h s : ℕ), Fits fam 132178 →
    924 ≤ h → h≤1107 → i≤L → L≤j → (131071+h)*b ≤ L →
    Desk ρ fam P b u n L h s → v.Cap ρ fam P → Stock policy ρ fam b u W L h s

theorem begin_rate (hv : v.Valid b n)
    (hw : Window policy b u W 0 i j 0 0 (v.rule b u n 0 0)) :
    Start policy b u W i j n v := by
  intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
  exact ⟨0,0,fun _ => 0,fun _ => le_rfl,unmarked ρ fam,
    hw _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp [Tariff.rule]⟩⟩

theorem Start.step (hprev : Start policy b u W i j n v)
    (hb : 10000*262144+v.w*132178≤v.c+v.w*(m+1))
    (hv : v'.Valid b n)
    (hw : Window policy b u W 1 i j 132178 m (v'.rule b u n v.c v.w)) :
    Start policy b u W i j n v' := by
  intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
  by_cases hcap : v.Cap ρ fam P
  · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
  obtain ⟨Q,hQ,hg,hr⟩ := marked_fail hcap
  rw [Nat.zero_add] at hr
  have ho : 132178≤height 132178 Q := by
    simpa only [hg,mul_one] using height_floor hQ.ne_zero 132178
  have hu := agree_total_le IRSProfile.card_index hQ hg (grid ρ) (word ρ fam)
  have hn : height 132178 Q≤m := by
    by_contra! h
    have hy := Nat.mul_le_mul_left v.w (show m+1≤height 132178 Q from h)
    omega
  exact ⟨1,_,_,agree_le hQ hg _ _,linear_mark hQ hg fit ρ,
    hw _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩

def Done (policy : Goal) (b u W i j n : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [CharP k 2130706433] (ρ : K →+* k) (fam : Family)
    (P : Scalar7109.Discs.Biv k) (L h s : ℕ), Fits fam 132178 →
    924 ≤ h → h≤1107 → i≤L → L≤j → (131071+h)*b ≤ L →
    Desk ρ fam P b u n L h s → Stock policy ρ fam b u W L h s

theorem Start.done (hprev : Start policy b u W i j n v)
    (hw : 10000≤v.w) (hc : 10000*(262144-178286+132178)≤v.c) :
    Done policy b u W i j n := by
  intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
  exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
    ((BoxTiny19.fits_data ρ fit).lineCap (grid_inj ρ) IRSProfile.card_index (by rwa [zero_add]) (by rwa [zero_add]) P)

theorem Done.join (h₁ : Done policy b u W i t n) (h₂ : Done policy b u W (t+1) j n) : Done policy b u W i j n := by
  intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
  by_cases h : L≤t
  · exact h₁ k ρ fam P L _ s fit hf hh hi h hd hq
  exact h₂ k ρ fam P L _ s fit hf hh (by omega) hj hd hq

theorem pack
    (hp : ∀ n, (u+2)/3 ≤ n → n ≤ u → Done policy b u W i j n) : Low policy b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hx hm hs ht hi hj
  obtain ⟨ν,hn,hn',_,hh⟩ := basis (E:=E) ha.prime.ne_zero hx hm
  subst b
  exact hp ν.degree hn hn' k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
    (altitude_degree _ ha.prime.ne_zero) (fun _ hv hc => Tariff.apply_cost hh ht hv hc)

end Broad19.Jet
end Aster71.Contact
end
end
section
/-! All sizes on the last weight level share a single set of physical rows. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
noncomputable section
namespace Aster71.Contact.Piece19
open Finset Swell MarkMove18 Disc18 Broad19.Jet
variable{lo hi dep b u W r i j m n t c w k:ℕ}{v v':Broad19.Jet.Tariff}
def costPeak(b u lo hi n:ℕ)(v:Broad19.Jet.Tariff):Bool:=(List.range (hi+1)).all fun t=>
 decide (lo≤t→(v.base b u t).g+(v.base b u n).h≤(v.base b u n).g+(v.base b u t).h)
theorem broad(hm:lo≤t)(hu:t≤hi)(h:costPeak b u lo hi n v=true)
  (q:Vault19.Window dep b u W r i j m k (v.rule b u n c w)):
  Window (VaultPlan dep b u W) b u W r i j m k (v.rule b u t c w):=by
 intro L h₀ x s U hf hh hl hr hm' hn hd hg
 apply q L h₀ x s U hf hh hl hr hm' hn hd
 unfold costPeak at h
 have ha:=of_decide_eq_true (List.all_eq_true.mp h t (List.mem_range.mpr (by omega))) hm
 have hs:(v.base b u t).f=(v.base b u n).f:=rfl
 simp only[Rule.Holds,Broad19.Jet.Tariff.rule,hs] at hg ⊢
 exact⟨by omega,hg.2⟩
def Track19(dep b u W i j lo hi:ℕ)(v:Broad19.Jet.Tariff):Prop:=
 ∀t,lo≤t→t≤hi→ Start (VaultPlan dep b u W) b u W i j t v
theorem wide(hx:v.Valid b (lo))(ht:lo≤t):v.Valid b t:=
 ⟨hx.net,by have:=hx.fits;omega,hx.scale,hx.height⟩
theorem beginAll(hv:v.Valid b (lo))(hp:costPeak b u lo hi n v=true)
  (h:Vault19.Window dep b u W 0 i j 0 0 (v.rule b u n 0 0)):
  Track19 dep b u W i j lo hi v:=by
 intro t hl hr
 exact begin_rate (wide hv hl) (broad hl hr hp h)
theorem Track19.next(ha:Track19 dep b u W i j lo hi v)
  (hb:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (hv:v'.Valid b (lo))(hp:costPeak b u lo hi n v'=true)
  (h:Vault19.Window dep b u W 1 i j 132178 m (v'.rule b u n v.c v.w)):
  Track19 dep b u W i j lo hi v':=by
 intro t hl hr
 exact(ha t hl hr).step hb (wide hv hl) (broad hl hr hp h)
def Paid(dep b u W i j lo hi:ℕ):Prop:=
 ∀t,lo≤t→t≤hi→Done (VaultPlan dep b u W) b u W i j t
theorem Track19.done(ha:Track19 dep b u W i j lo hi v)
  (hw:10000≤v.w)(hc:10000*(262144-178286+132178)≤v.c):
  Paid dep b u W i j lo hi:=
 fun t hl hr=>(ha t hl hr).done hw hc
theorem Paid.span(ha:Paid dep b u W i k lo hi)
  (hb:Paid dep b u W (k+1) j lo hi):Paid dep b u W i j lo hi:=
 fun t hl hr=>(ha t hl hr).join (hb t hl hr)
theorem Paid.join(ha:Paid dep b u W i j lo k)
  (hb:Paid dep b u W i j (k+1) hi):Paid dep b u W i j lo hi:=by
 intro t hl hr
 by_cases hn:t≤k
 · exact ha t hl hn
 exact hb t (by omega) hr
theorem Paid.pay(ha:Paid dep b u W i j ((u+2)/3) u):Vault19.Low dep b u W i j:=
 Broad19.Jet.pack (b:=b) (u:=u) (W:=W) (i:=i) (j:=j) (policy:=VaultPlan dep b u W) ha
end Aster71.Contact.Piece19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Piece19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nr0H:Hexa18.Net 132178 17 1270 4992 0 0 1152 282 16990 2245704220:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨3574,0,12852,1,by decide+kernel⟩
 · exact⟨1152,2637,17696,1,by decide+kernel⟩
 · exact⟨10722,15704,205668,9,by decide+kernel⟩
 · exact⟨1152,990,28362,1,by decide+kernel⟩
 · exact⟨3574,2139,92816,3,by decide+kernel⟩
 · exact⟨2304,333,68840,2,by decide+kernel⟩
 · exact⟨4608,431,141325,4,by decide+kernel⟩
 · exact⟨1000,0,40582,1,by decide+kernel⟩
 · exact⟨918,0,43944,1,by decide+kernel⟩
 · exact⟨2500,0,144024,3,by decide+kernel⟩
 · exact⟨5000,0,386056,7,by decide+kernel⟩
 · exact⟨8495,0,668123,12,by decide+kernel⟩
 · exact⟨625,0,62559,1,by decide+kernel⟩
 · exact⟨6426,0,732600,11,by decide+kernel⟩
 · exact⟨5000,0,627740,9,by decide+kernel⟩
 · exact⟨500,0,76860,1,by decide+kernel⟩
theorem nr0I:Hexa18.Net 132178 17 1820 2474 921 0 1288 0 14684 2133172784:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:12+1≤ i
 · exact Hexa18.Shift19.pitch (t:=12) (by decide+kernel) hi hz
 have hl:i≤12:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2209,1237,15582,1,by decide+kernel⟩
 · exact⟨4418,715,36295,2,by decide+kernel⟩
 · exact⟨5000,0,70676,3,by decide+kernel⟩
 · exact⟨7342,0,133061,5,by decide+kernel⟩
 · exact⟨3671,0,93143,3,by decide+kernel⟩
 · exact⟨1000,0,36863,1,by decide+kernel⟩
 · exact⟨3671,0,159673,4,by decide+kernel⟩
 · exact⟨7342,0,398788,9,by decide+kernel⟩
 · exact⟨3671,0,243199,5,by decide+kernel⟩
 · exact⟨7342,0,583484,11,by decide+kernel⟩
theorem nr0J:Hexa18.Net 132178 17 1462 2800 922 0 1298 0 15020 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:11+1≤ i
 · exact Hexa18.Shift19.pitch (t:=11) (by decide+kernel) hi hz
 have hl:i≤11:=by omega
 interval_cases i
 · exact⟨4980,0,10040,1,by decide+kernel⟩
 · exact⟨2220,1400,15560,1,by decide+kernel⟩
 · exact⟨6660,1120,55080,3,by decide+kernel⟩
 · exact⟨5020,0,71560,3,by decide+kernel⟩
 · exact⟨1502,0,26726,1,by decide+kernel⟩
 · exact⟨1250,0,31058,1,by decide+kernel⟩
 · exact⟨1004,0,37454,1,by decide+kernel⟩
 · exact⟨3755,0,160357,4,by decide+kernel⟩
 · exact⟨2500,0,133234,3,by decide+kernel⟩
 · exact⟨740,0,49358,1,by decide+kernel⟩
end Aster71.Contact.Piece19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Piece19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nr0K:Hexa18.Net 132178 14 0 5402 0 446 1384 0 17678 2336683249:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨2768,0,14464,1,by decide+kernel⟩
 · exact⟨1384,2924,17232,1,by decide+kernel⟩
 · exact⟨1384,1384,23392,1,by decide+kernel⟩
 · exact⟨4152,3080,82632,3,by decide+kernel⟩
 · exact⟨1384,424,30624,1,by decide+kernel⟩
 · exact⟨1384,78,32320,1,by decide+kernel⟩
 · exact⟨8839,0,247239,7,by decide+kernel⟩
 · exact⟨1000,0,43464,1,by decide+kernel⟩
 · exact⟨8839,0,400992,9,by decide+kernel⟩
 · exact⟨2500,0,155088,3,by decide+kernel⟩
 · exact⟨8839,0,588317,11,by decide+kernel⟩
 · exact⟨5000,0,417496,7,by decide+kernel⟩
 · exact⟨7232,0,707952,11,by decide+kernel⟩
end Aster71.Contact.Piece19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Piece19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nr0z:Hexa18.Net 132178 20 3754 2849 1436 525 0 0 15335 2107544152:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:12+1≤ i
 · exact Hexa18.Shift19.pitch (t:=12) Kq hi hz
 have hl:i≤12:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1436,1687,17128,1,by decide+kernel⟩
 · exact⟨5190,3080,58860,3,by decide+kernel⟩
 · exact⟨5000,0,69430,3,by decide+kernel⟩
 · exact⟨32480,2095,563580,22,by decide+kernel⟩
 · exact⟨1250,0,29806,1,by decide+kernel⟩
 · exact⟨1000,0,36056,1,by decide+kernel⟩
 · exact⟨15335,0,600456,16,by decide+kernel⟩
 · exact⟨2500,0,127598,3,by decide+kernel⟩
 · exact⟨5000,0,341062,7,by decide+kernel⟩
 · exact⟨4810,0,353602,7,by decide+kernel⟩
theorem nr0A:Hexa18.Net 132178 20 3144 3733 1365 393 0 0 15885 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:13+1≤ i
 · exact Hexa18.Shift19.pitch (t:=13) Kq hi hz
 have hl:i≤13:=by omega
 interval_cases i
 · exact⟨4509,0,10982,1,by decide+kernel⟩
 · exact⟨1365,2063,17270,1,by decide+kernel⟩
 · exact⟨4509,3988,62946,3,by decide+kernel⟩
 · exact⟨4095,1396,77808,3,by decide+kernel⟩
 · exact⟨30594,7255,603080,22,by decide+kernel⟩
 · exact⟨1250,0,31097,1,by decide+kernel⟩
 · exact⟨5491,0,174460,5,by decide+kernel⟩
 · exact⟨15885,0,610008,16,by decide+kernel⟩
 · exact⟨2500,0,133514,3,by decide+kernel⟩
 · exact⟨5491,0,329334,7,by decide+kernel⟩
 · exact⟨5000,0,358303,7,by decide+kernel⟩
 · exact⟨625,0,57704,1,by decide+kernel⟩
theorem nr0B:Hexa18.Net 132178 20 6200 654 1573 0 0 0 12227 1983378061:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:8+1≤ i
 · exact Hexa18.Shift19.pitch (t:=8) Kq hi hz
 have hl:i≤8:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2500,0,15000,1,by decide+kernel⟩
 · exact⟨27773,1135,253362,14,by decide+kernel⟩
 · exact⟨12227,0,179222,8,by decide+kernel⟩
 · exact⟨12227,0,269006,10,by decide+kernel⟩
 · exact⟨12227,0,376606,12,by decide+kernel⟩
 · exact⟨12227,0,501936,14,by decide+kernel⟩
theorem nr0C:Hexa18.Net 132178 20 5501 1011 1744 0 0 0 12755 2008189034:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:8+1≤ i
 · exact Hexa18.Shift19.pitch (t:=8) Kq hi hz
 have hl:i≤8:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2347,204,15306,1,by decide+kernel⟩
 · exact⟨27245,3775,256530,14,by decide+kernel⟩
 · exact⟨12755,0,177422,8,by decide+kernel⟩
 · exact⟨1250,0,26999,1,by decide+kernel⟩
 · exact⟨12755,0,373378,12,by decide+kernel⟩
 · exact⟨12755,0,495131,14,by decide+kernel⟩
theorem nr0D:Hexa18.Net 132178 20 4584 1784 1816 0 0 0 13600 2047883291:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:8+1≤ i
 · exact Hexa18.Shift19.pitch (t:=8) Kq hi hz
 have hl:i≤8:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1840,880,16320,1,by decide+kernel⟩
 · exact⟨13200,4000,130800,7,by decide+kernel⟩
 · exact⟨5000,0,66248,3,by decide+kernel⟩
 · exact⟨1250,0,27916,1,by decide+kernel⟩
 · exact⟨3400,0,92048,3,by decide+kernel⟩
 · exact⟨6800,0,245112,7,by decide+kernel⟩
theorem nr0E:Hexa18.Net 132178 20 3849 3385 1383 0 0 0 14769 2105227199:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:11+1≤ i
 · exact Hexa18.Shift19.pitch (t:=11) Kq hi hz
 have hl:i≤11:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2766,3385,34468,2,by decide+kernel⟩
 · exact⟨1744,1008,19536,1,by decide+kernel⟩
 · exact⟨5000,0,69304,3,by decide+kernel⟩
 · exact⟨30468,3373,588812,22,by decide+kernel⟩
 · exact⟨4923,0,120601,4,by decide+kernel⟩
 · exact⟨1000,0,35919,1,by decide+kernel⟩
 · exact⟨14769,0,620232,16,by decide+kernel⟩
 · exact⟨1641,0,86042,2,by decide+kernel⟩
 · exact⟨5000,0,339809,7,by decide+kernel⟩
theorem nr0F:Hexa18.Net 132178 20 3064 3856 1540 0 0 0 15396 2160401656:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:10+1≤ i
 · exact Hexa18.Shift19.pitch (t:=10) Kq hi hz
 have hl:i≤10:=by omega
 interval_cases i
 · exact⟨4604,0,10792,1,by decide+kernel⟩
 · exact⟨1540,1928,16920,1,by decide+kernel⟩
 · exact⟨1540,1280,20776,1,by decide+kernel⟩
 · exact⟨4620,776,73848,3,by decide+kernel⟩
 · exact⟨7698,0,130794,5,by decide+kernel⟩
 · exact⟨1250,0,31082,1,by decide+kernel⟩
 · exact⟨5396,0,176760,5,by decide+kernel⟩
 · exact⟨3849,0,156952,4,by decide+kernel⟩
 · exact⟨2500,0,133184,3,by decide+kernel⟩
theorem nr0G:Hexa18.Net 132178 18 2932 4564 1252 0 0 0 15817 2185894064:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:12+1≤ i
 · exact Hexa18.Shift19.pitch (t:=12) Kq hi hz
 have hl:i≤12:=by omega
 interval_cases i
 · exact⟨4184,0,11632,1,by decide+kernel⟩
 · exact⟨1252,2282,17496,1,by decide+kernel⟩
 · exact⟨12552,13264,194688,9,by decide+kernel⟩
 · exact⟨3756,2060,81156,3,by decide+kernel⟩
 · exact⟨28372,10709,639116,22,by decide+kernel⟩
 · exact⟨1250,0,31634,1,by decide+kernel⟩
 · exact⟨15817,0,487290,14,by decide+kernel⟩
 · exact⟨15817,0,626520,16,by decide+kernel⟩
 · exact⟨2500,0,136100,3,by decide+kernel⟩
 · exact⟨15817,0,957117,20,by decide+kernel⟩
 · exact⟨5000,0,366612,7,by decide+kernel⟩
end Aster71.Contact.Piece19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Piece19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nbK8:Slide19.Info 2 1 17 26 17 103770000000000000 101132801265 ⟨17,50,29,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101132801265,88277,224,3784201,475600⟩) Kq
theorem nlz3:Vault19.Window 3 26 17 103770000000000000 0 3431870 3779462 0 0 ⟨10000,60266166220,15335,57879523040,0,0⟩:=
 Vault19.buy nbK8 ⟨⟨740496,287423,1120417,608339,2968,0,⟨12805935963802653444128,102232532949097889650,0⟩⟩,⟨33961078207679481958617048,1178225481,(Aster71.Swell.naa6 11 67863 227509960 33342567 45242 0 45244 1473192553396 0x18fbd311b2f1fa6d2b6de3bd3fa749e64fe76a3afc42a2b0748d3d564998a456f292252deddc7e0f3d3b653053ef2cbf7cc0fb657d3d78a3)⟩⟩ Kq
theorem nlz4:Vault19.Window 3 26 17 103770000000000000 0 3779463 3950879 0 0 ⟨10000,60266166220,15335,57879523040,0,0⟩:=
 Vault19.buy nbK8 ⟨⟨740496,287096,1082625,610185,2923,0,⟨12931445668743526311413,102422972599671548263,0⟩⟩,⟨32803230917752106069693670,1182872131,(Aster71.Swell.naa6 18 39107 213613975 11311112 23465 3172922 46929 1210844506554 0x5ace4cbda0fd845e2d3a0287f488417b227a67e7e58734f54358156ba4278534955ba48d557b790516995cc0db829935688b8a3fb0fc027d781c292244b0acdc966f287c78027918c254c88771dd1c2851c6c8fbe1a332dcd4aa9)⟩⟩ Kq
theorem nlz5:Vault19.Window 3 26 17 103770000000000000 0 3950880 4036588 0 0 ⟨10000,60266166220,15335,57879523040,0,0⟩:=
 Vault19.buy nbK8 ⟨⟨765473,301095,1120417,634304,3113,0,⟨15323018263591280408570,118377024575016109242,0⟩⟩,⟨38260633216336088638299238,1230862051,(Aster71.Swell.naa6 23 35545 218903369 9768453 20312 2170957 45703 765691380405 0xfed2f2192a6260d3a0794100ab3b21f5bd686f6aca2dfd8edd04fc6dd35de8b9f5d742919d37486c2f377f5dcd2424eef85f50889fbabb2d205978bed560770257ec77aff6a94ef2a7df3132611d14ce99722c17f7206454c6a05645ad8ae3ffeb44bb62a705208d3962e93d71529c5218e)⟩⟩ Kq
theorem nlz6:Vault19.Window 3 26 17 103770000000000000 0 4036589 4122296 0 0 ⟨10000,60266166220,15335,57879523040,0,0⟩:=
 Vault19.buy nbK8 ⟨⟨740496,293141,1090423,616947,3092,0,⟨13743559179258744858480,102021872247350838416,0⟩⟩,⟨33398172948142503837386564,1188999469,(Aster71.Swell.naa6 41 29199 210422602 4828104 12977 2528557 35690 585104750890 0x66f8014b16835f40c4e88111750d44088aa6215c4f53434a616f1768d6d8a426b8de0a4ac66b89259fba15f6f64b5ca53ac27057e2a6f8be2f5f2b054f9c6d8cb534df3c7356b196b1d15163bbd58678b3dd76e1a537565b6b16ba0798d8c14d8e0fcca37738e85bb2da5c1cae9721f9813fd1f652962e737b2f0e6fa41d1866d3c39e8ae4cf9afedb80b87b1ce03ff699b3e44bd79726079887815deca2a1ea2426d549d56795fec5713879f9d6002ee9c0755a694d94b91b5b3003f7b4e5d4b14209e4f58c5e581)⟩⟩ Kq
theorem nAv1:Vault19.Window 3 26 17 103770000000000000 0 3431870 4122296 0 0 ⟨10000,60266166220,15335,57879523040,0,0⟩:=
 (Vault19.Window.joinL nlz3 (Vault19.Window.joinL nlz4 (Vault19.Window.joinL nlz5 nlz6)))
theorem nq9I:Broad19.Jet.Tariff.Valid 26 6 ⟨20,3754,2849,1436,525,0,0,15335,2107544152⟩:=
 ⟨nr0z,by decide,by decide,by decide⟩
theorem nB8e:Track19 3 26 17 103770000000000000 3431870 4122296 6 7 ⟨20,3754,2849,1436,525,0,0,15335,2107544152⟩:=
 beginAll (n:=6) nq9I Kq nAv1
theorem nm2T:Slide19.Info 2 1 17 26 17 103770000000000000 101132801265 ⟨17,50,29,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101132801265,88277,224,3784201,475600⟩) Kq
theorem nlz7:Vault19.Window 3 26 17 103770000000000000 1 3431870 4122296 132178 165689 ⟨10000,63688281156,15885,59396920000,2107544152,15335⟩:=
 Vault19.buy nm2T ⟨⟨729637,299301,1469288,796258,4974,31,⟨26256503949596460271888,0,10615580331319810510420⟩⟩,⟨56539081075161196455084892,1085843869,[(424009,545093490)]⟩⟩ Kq
theorem nAv2:Vault19.Window 3 26 17 103770000000000000 1 3431870 4122296 132178 165689 ⟨10000,63688281156,15885,59396920000,2107544152,15335⟩:=
 nlz7
theorem nq9J:Broad19.Jet.Tariff.Valid 26 6 ⟨20,3144,3733,1365,393,0,0,15885,2160360000⟩:=
 ⟨nr0A,by decide,by decide,by decide⟩
theorem nB8f:Track19 3 26 17 103770000000000000 3431870 4122296 6 7 ⟨20,3144,3733,1365,393,0,0,15885,2160360000⟩:=
 nB8e.next (m:=165689) (n:=7) Kq nq9J Kq nAv2
theorem noy8:Paid 3 26 17 103770000000000000 3431870 4122296 6 7:=
 nB8f.done (by decide) Kq
theorem nc85:Slide19.Info 2 1 17 26 17 103770000000000000 101132801265 ⟨17,50,29,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101132801265,88277,224,3784201,475600⟩) Kq
theorem nlz8:Vault19.Window 3 26 17 103770000000000000 0 4122297 4465130 0 0 ⟨10000,45934771196,12227,56034263159,0,0⟩:=
 Vault19.buy nc85 ⟨⟨803439,320678,1279834,662556,2840,0,⟨18797284451741634971338,184912123223399927567,0⟩⟩,⟨52823156025123459069531814,1391437342,(Aster71.Swell.naa6 19 52418 261530717 18875690 26209 0 52420 1393643938620 0x5a621e434b931e722f39182ef8818dc93ff19b725a7278e3f461824aeda469ca171cbb6295ff236e04e75706bd8e0173f404461012fa4c83834afb1daf59ba9edbb510885f1cc481a3d0006c634655b4c77c57816baae41636418cb639af83ed)⟩⟩ Kq
theorem nlz9:Vault19.Window 3 26 17 103770000000000000 0 4465131 4807964 0 0 ⟨10000,45934771196,12227,56034263159,0,0⟩:=
 Vault19.buy nc85 ⟨⟨803439,331495,1447552,658109,2476,0,⟨19453601360142434823450,237445112560868906611,0⟩⟩,⟨79044788706271462702076917,1564901023,[(234808,428587393),(422655,712755837),(610502,1022436246)]⟩⟩ Kq
theorem nAv3:Vault19.Window 3 26 17 103770000000000000 0 4122297 4807964 0 0 ⟨10000,45934771196,12227,56034263159,0,0⟩:=
 (Vault19.Window.joinL nlz8 nlz9)
theorem nq9K:Broad19.Jet.Tariff.Valid 26 6 ⟨20,6200,654,1573,0,0,0,12227,1983378061⟩:=
 ⟨nr0B,by decide,by decide,by decide⟩
theorem nB8g:Track19 3 26 17 103770000000000000 4122297 4807964 6 7 ⟨20,6200,654,1573,0,0,0,12227,1983378061⟩:=
 beginAll (n:=7) nq9K Kq nAv3
theorem nc86:Slide19.Info 2 1 17 26 17 103770000000000000 101132801265 ⟨17,50,29,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101132801265,88277,224,3784201,475600⟩) Kq
theorem nlA0:Vault19.Window 3 26 17 103770000000000000 1 4122297 4465130 132178 184362 ⟨10000,48624609596,12755,56505671646,1983378061,12227⟩:=
 Vault19.buy nc86 ⟨⟨818359,330327,1299052,675751,2905,0,⟨20658922615935502965496,206519244919516385323,0⟩⟩,⟨58905505691997611266148114,1434507646,(Aster71.Swell.naa6 16 53995 266537062 19629205 35997 0 53997 1480275971877 0x747d3eca07d8eceebfd5ed39e78c629a0d527c792538d913cb1b78fe7a304efaa8edb9212b55318900df69f8e49c39918d846be06b9a47fe9a68a4985f336ed4895f6cb5d53a32bd0487c0c857c2fd5f8c)⟩⟩ Kq
theorem nlA1:Vault19.Window 3 26 17 103770000000000000 1 4465131 4807964 132178 184362 ⟨10000,48624609596,12755,56505671646,1983378061,12227⟩:=
 Vault19.buy nc86 ⟨⟨818359,341469,1469288,671183,2532,0,⟨21375895711102235341627,264742974047443873185,0⟩⟩,⟨84797364721400677826978642,1614222773,(Aster71.Swell.mesh18 193499 1 1 397736785 257594552 [61767304,339981])⟩⟩ Kq
theorem nAv4:Vault19.Window 3 26 17 103770000000000000 1 4122297 4807964 132178 184362 ⟨10000,48624609596,12755,56505671646,1983378061,12227⟩:=
 (Vault19.Window.joinL nlA0 nlA1)
theorem nq9L:Broad19.Jet.Tariff.Valid 26 6 ⟨20,5501,1011,1744,0,0,0,12755,2008189034⟩:=
 ⟨nr0C,by decide,by decide,by decide⟩
theorem nB8h:Track19 3 26 17 103770000000000000 4122297 4807964 6 7 ⟨20,5501,1011,1744,0,0,0,12755,2008189034⟩:=
 nB8g.next (m:=184362) (n:=7) Kq nq9L Kq nAv4
theorem nc87:Slide19.Info 2 1 17 26 17 103770000000000000 101132801265 ⟨17,50,29,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101132801265,88277,224,3784201,475600⟩) Kq
theorem nlA2:Vault19.Window 3 26 17 103770000000000000 1 4122297 4465130 132178 180257 ⟨10000,52876504704,13600,57259862529,2008189034,12755⟩:=
 Vault19.buy nc87 ⟨⟨818359,330327,1299052,675827,2908,0,⟨20665364669647723804019,206265157390407331869,0⟩⟩,⟨59254365291239256970585549,1433830201,(Aster71.Swell.naa6 14 64994 270200990 26472354 38997 0 64996 2572290275472 0x23eb383b0d7b57bfee431e6bb3f1e3cd2fed0277147a97c426b8ac452f2bff57df56152feb51f758f5850fa0f4fab6082c9b128143eabcb08e728927cc937aebe00d12316b6a3a007)⟩⟩ Kq
theorem nlA3:Vault19.Window 3 26 17 103770000000000000 1 4465131 4807964 132178 180257 ⟨10000,52876504704,13600,57259862529,2008189034,12755⟩:=
 Vault19.buy nc87 ⟨⟨818359,341469,1419729,675131,2677,0,⟨21734662935904354693894,251592077114420194107,0⟩⟩,⟨75306770957334040073423761,1560987562,[(120936,329976086),(241873,424381792),(332576,545823155),(453513,738892882),(574450,932199891),(725621,1173981007)]⟩⟩ Kq
theorem nAv5:Vault19.Window 3 26 17 103770000000000000 1 4122297 4807964 132178 180257 ⟨10000,52876504704,13600,57259862529,2008189034,12755⟩:=
 (Vault19.Window.joinL nlA2 nlA3)
theorem nq9M:Broad19.Jet.Tariff.Valid 26 6 ⟨20,4584,1784,1816,0,0,0,13600,2047883291⟩:=
 ⟨nr0D,by decide,by decide,by decide⟩
theorem nB8i:Track19 3 26 17 103770000000000000 4122297 4807964 6 7 ⟨20,4584,1784,1816,0,0,0,13600,2047883291⟩:=
 nB8h.next (m:=180257) (n:=7) Kq nq9M Kq nAv5
theorem nm2U:Slide19.Info 2 1 17 26 17 103770000000000000 101132801265 ⟨17,50,29,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101132801265,88277,224,3784201,475600⟩) Kq
theorem nlA4:Vault19.Window 3 26 17 103770000000000000 1 4122297 4807964 132178 174351 ⟨10000,58617519636,14769,58349396781,2047883291,13600⟩:=
 Vault19.buy nm2U ⟨⟨739274,304449,1469288,680389,3052,18,⟨18881176911093397573192,125937267883193374866,3846279065461251331878⟩⟩,⟨48964604811655051848071608,1251088382,(Aster71.Swell.mesh18 172521 1 1 337640526 168373868 [79803696,229607])⟩⟩ Kq
theorem nAv6:Vault19.Window 3 26 17 103770000000000000 1 4122297 4807964 132178 174351 ⟨10000,58617519636,14769,58349396781,2047883291,13600⟩:=
 nlA4
theorem nq9N:Broad19.Jet.Tariff.Valid 26 6 ⟨20,3849,3385,1383,0,0,0,14769,2105227199⟩:=
 ⟨nr0E,by decide,by decide,by decide⟩
theorem nB8j:Track19 3 26 17 103770000000000000 4122297 4807964 6 7 ⟨20,3849,3385,1383,0,0,0,14769,2105227199⟩:=
 nB8i.next (m:=174351) (n:=7) Kq nq9N Kq nAv6
theorem nm2V:Slide19.Info 2 1 17 26 17 103770000000000000 101132801265 ⟨17,50,29,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101132801265,88277,224,3784201,475600⟩) Kq
theorem nlA5:Vault19.Window 3 26 17 103770000000000000 1 4122297 4807964 132178 167130 ⟨10000,61801200592,15396,59397711464,2105227199,14769⟩:=
 Vault19.buy nm2V ⟨⟨580807,244860,1936602,652010,3932,32,⟨11840289328760244766587,2114276686931111553,4755924165522671155059⟩⟩,⟨26650509872595039789040868,893786385,[(346885,484002305)]⟩⟩ Kq
theorem nAv7:Vault19.Window 3 26 17 103770000000000000 1 4122297 4807964 132178 167130 ⟨10000,61801200592,15396,59397711464,2105227199,14769⟩:=
 nlA5
theorem nq9O:Broad19.Jet.Tariff.Valid 26 6 ⟨20,3064,3856,1540,0,0,0,15396,2160401656⟩:=
 ⟨nr0F,by decide,by decide,by decide⟩
theorem nB8k:Track19 3 26 17 103770000000000000 4122297 4807964 6 7 ⟨20,3064,3856,1540,0,0,0,15396,2160401656⟩:=
 nB8j.next (m:=167130) (n:=7) Kq nq9O Kq nAv7
theorem noy9:Paid 3 26 17 103770000000000000 4122297 4807964 6 7:=
 nB8k.done (by decide) Kq
theorem nbK9:Slide19.Info 2 1 17 26 17 103770000000000000 101132801265 ⟨17,50,29,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101132801265,88277,224,3784201,475600⟩) Kq
theorem nlA6:Vault19.Window 3 26 17 103770000000000000 0 3431870 4122296 0 0 ⟨10000,65357755892,15817,60317613152,0,0⟩:=
 Vault19.buy nbK9 ⟨⟨791656,314612,1253705,647211,2733,0,⟨17140416360091325438783,178154883960930753531,0⟩⟩,⟨57451601060813263959902812,1378670059,[(139281,306150214),(278562,438238560),(417843,651655238),(612837,950900131)]⟩⟩ Kq
end Aster71.Contact.Piece19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Piece19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nlA7:Vault19.Window 3 26 17 103770000000000000 0 4122297 4465130 0 0 ⟨10000,65357755892,15817,60317613152,0,0⟩:=
 Vault19.buy nbK9 ⟨⟨791656,325594,1255235,662362,3124,0,⟨19414320887258154414483,164326627083226463339,0⟩⟩,⟨54967433797430045041857936,1358348161,[(96095,267958872),(172971,321679787),(249848,390237350),(326724,486622479),(403600,598963151),(499696,739499934),(595791,880099940),(730325,1077000013)]⟩⟩ Kq
theorem nlA8:Vault19.Window 3 26 17 103770000000000000 0 4465131 4636547 0 0 ⟨10000,65357755892,15817,60317613152,0,0⟩:=
 Vault19.buy nbK9 ⟨⟨802252,325594,1255235,668329,2985,0,⟨19900997117057630577616,176057780601938987880,0⟩⟩,⟨54978794910968237944400967,1386708519,(Aster71.Swell.naa6 11 64063 258183807 26331419 51250 0 51253 1331361202527 0x60d9aaaec3837f3e6216aae98773e631f9bc0fe390be54b3d39e4e3b416832edb1d6144042cecbd20ad3ab2fd053e14aa88589e6aa590dc)⟩⟩ Kq
theorem nlA9:Vault19.Window 3 26 17 103770000000000000 0 4636548 4807964 0 0 ⟨10000,65357755892,15817,60317613152,0,0⟩:=
 Vault19.buy nbK9 ⟨⟨802252,329952,1255235,675066,3127,0,⟨20975571904043443487081,169793786346316432248,0⟩⟩,⟨53348124581962598504191425,1383040691,(Aster71.Swell.naa6 44 29214 245580563 5035325 10956 930048 40170 684717453810 0x3d348e4d375d5ae351626cd978fc6d178a46e07cbe7cbe75a35c4ace341d83442fc365fdc4c59466b40244f64c52db8c4058c5b5aa19fad518cbb76b4ea4d70e151a2060d11ab3aa0973933c03c78ee959a0054312b65a47bb6afc22b6506d3296ec5150dbd4d588d95dcc59617af13f57e369282fca3cf3105578ccc8682af98f5b80327328b2b0091972d93af3a09a8bcd115cc117ac14bee4abe0c5a5e747da48188f1f6b752e02b57cc8a990f2a173d5fd2a24571a4fc51042ecbc8cca1e247e260032652ce0c78a8dd938273ffca1aa9dd7110c98a5d)⟩⟩ Kq
theorem nAv8:Vault19.Window 3 26 17 103770000000000000 0 3431870 4807964 0 0 ⟨10000,65357755892,15817,60317613152,0,0⟩:=
 (Vault19.Window.joinL nlA6 (Vault19.Window.joinL nlA7 (Vault19.Window.joinL nlA8 nlA9)))
theorem nq9P:Broad19.Jet.Tariff.Valid 26 8 ⟨18,2932,4564,1252,0,0,0,15817,2185894064⟩:=
 ⟨nr0G,by decide,by decide,by decide⟩
theorem nB8l:Track19 3 26 17 103770000000000000 3431870 4807964 8 8 ⟨18,2932,4564,1252,0,0,0,15817,2185894064⟩:=
 beginAll (n:=8) nq9P Kq nAv8
theorem noz0:Paid 3 26 17 103770000000000000 3431870 4807964 8 8:=
 nB8l.done (by decide) Kq
theorem nbL0:Slide19.Info 2 1 17 26 17 103770000000000000 101132801265 ⟨17,50,29,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101132801265,88277,224,3784201,475600⟩) Kq
theorem nlB0:Vault19.Window 3 26 17 103770000000000000 0 3431870 3779462 0 0 ⟨10000,70931900120,16990,61769931740,0,0⟩:=
 Vault19.buy nbL0 ⟨⟨841509,322581,1279834,680750,2841,0,⟨20070431960623691330743,206182297600345085980,0⟩⟩,⟨67575679293686377856966983,1415205090,(Aster71.Swell.mesh18 731183 4 1 345363323 227113578 [53608889,237408])⟩⟩ Kq
theorem nlB1:Vault19.Window 3 26 17 103770000000000000 0 3779463 3950879 0 0 ⟨10000,70931900120,16990,61769931740,0,0⟩:=
 Vault19.buy nbL0 ⟨⟨814051,322581,1160942,680649,3615,0,⟨20321482994531332716526,131305597004297092087,0⟩⟩,⟨51613138336031541833749329,1282959957,[(76164,237203854),(152329,284755362),(228494,350515030),(304659,431907681),(380824,538166289),(476030,671086178),(571236,804061568),(704525,990277005)]⟩⟩ Kq
theorem nlB2:Vault19.Window 3 26 17 103770000000000000 0 3950880 4036588 0 0 ⟨10000,70931900120,16990,61769931740,0,0⟩:=
 Vault19.buy nbL0 ⟨⟨814051,322581,1160942,681782,3615,0,⟨20401691704795631975160,131768659231299087020,0⟩⟩,⟨49430115390734120124566804,1282959957,(Aster71.Swell.naa6 13 63470 232020107 25836881 38082 0 63473 2252636966424 0x2bc462061f218ec62e3e8f40a3fb07d3c3fb98aa9949bad38c44f4ed6157ee227a84381725f68caba1c7055878c1c9d647e058a2f6abe249d60312312f569ac89455cf)⟩⟩ Kq
theorem nlB3:Vault19.Window 3 26 17 103770000000000000 0 4036589 4122296 0 0 ⟨10000,70931900120,16990,61769931740,0,0⟩:=
 Vault19.buy nbL0 ⟨⟨814051,322581,1160942,684643,3663,0,⟨20725151695671955748876,123846419648177122374,0⟩⟩,⟨47122874668616656385898989,1277883311,(Aster71.Swell.naa6 54 24052 221529646 3589364 9621 9904 33674 338622679666 0x130004a871416d610b6972cfd5ffa816308de985ca351071492043bdff75020ad72eeab5c3bd219ec310b1e226be6b21969e2bb1593a478d70d7a890007922b49da6a2db074be6a61b1d480a7bdf18438a422b6dd727479cdba5984528f3524027aebc7c4e73dc694a4757428cf3b13b5b874ec47fbeb2d622ea9b07bd8534dc44c32933f0ad9f3d3dd927dc0326437e80e4631b2834d2d9e8ba3cfb77604a54435f42bef1ce08dd2859a2f342f8a01690c33f7c5cfefc65bd53a53d2634a5029f36ee852c7fed2e62b76c9a493036f70ad31fcb56246742cf53d402d85a0ed31f485368f790499a449f06d4ef8f8aeb5aa5d12acb3a9939e86a7d7be93d74b81b1d38)⟩⟩ Kq
theorem nAv9:Vault19.Window 3 26 17 103770000000000000 0 3431870 4122296 0 0 ⟨10000,70931900120,16990,61769931740,0,0⟩:=
 (Vault19.Window.joinL nlB0 (Vault19.Window.joinL nlB1 (Vault19.Window.joinL nlB2 nlB3)))
theorem nq9Q:Broad19.Jet.Tariff.Valid 26 9 ⟨17,1270,4992,0,0,1152,282,16990,2245704220⟩:=
 ⟨nr0H,by decide,by decide,by decide⟩
theorem nB8m:Track19 3 26 17 103770000000000000 3431870 4122296 9 11 ⟨17,1270,4992,0,0,1152,282,16990,2245704220⟩:=
 beginAll (n:=9) nq9Q Kq nAv9
theorem noz1:Paid 3 26 17 103770000000000000 3431870 4122296 9 11:=
 nB8m.done (by decide) Kq
theorem nc88:Slide19.Info 2 1 17 26 17 103770000000000000 101132801265 ⟨17,50,29,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101132801265,88277,224,3784201,475600⟩) Kq
theorem nlB4:Vault19.Window 3 26 17 103770000000000000 0 4122297 4465130 0 0 ⟨10000,60890223152,14684,60833431760,0,0⟩:=
 Vault19.buy nc88 ⟨⟨803439,320678,1279834,661924,2815,0,⟨18747678367663398255502,186872926983922879016,0⟩⟩,⟨53542958911847919671462092,1397112248,(Aster71.Swell.naa6 15 52418 262515109 18875082 34945 0 52420 1399341206320 0x253a1687e6200c901cfa27f51e1501838ee5110bde959784ccdea0b4c29641d52a8c2bf5ca8182f4d553eb56da9adefb7e584ef80a31b0109506fcecca304eff1c026f7d520ff8b32e964651)⟩⟩ Kq
theorem nlB5:Vault19.Window 3 26 17 103770000000000000 0 4465131 4807964 0 0 ⟨10000,60890223152,14684,60833431760,0,0⟩:=
 Vault19.buy nc88 ⟨⟨776339,320678,1279834,646354,2776,0,⟨17783887305465772868953,178622649492602000469,0⟩⟩,⟨50721194263617217422028412,1396381792,(Aster71.Swell.naa6 23 43266 258909066 11410196 21633 0 48676 1205786587736 0x8594b46d48937d49674ad489d95bf48f0173969982dfc9b5aa082b6106fc66aa8b6086f99995dbb802a6d65f63b71d37bcbfbaa54cc91d85fa8f7d97c8fae64c5c1614dc97754d26812d94f5f9b2d2a37364d30f7372743fbc1afdbb3a72aca2d69436248ce43daeb596cc44462b2512c402e78)⟩⟩ Kq
theorem nAw0:Vault19.Window 3 26 17 103770000000000000 0 4122297 4807964 0 0 ⟨10000,60890223152,14684,60833431760,0,0⟩:=
 (Vault19.Window.joinL nlB4 nlB5)
theorem nq9R:Broad19.Jet.Tariff.Valid 26 9 ⟨17,1820,2474,921,0,1288,0,14684,2133172784⟩:=
 ⟨nr0I,by decide,by decide,by decide⟩
theorem nB8n:Track19 3 26 17 103770000000000000 4122297 4807964 9 11 ⟨17,1820,2474,921,0,1288,0,14684,2133172784⟩:=
 beginAll (n:=11) nq9R Kq nAw0
theorem nm2W:Slide19.Info 2 1 17 26 17 103770000000000000 101132801265 ⟨17,50,29,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101132801265,88277,224,3784201,475600⟩) Kq
theorem nlB6:Vault19.Window 3 26 17 103770000000000000 1 4122297 4807964 132178 165429 ⟨10000,61752115312,15020,60319080000,2133172784,14684⟩:=
 Vault19.buy nm2W ⟨⟨573136,244861,1936602,666573,3811,40,⟨12457762908370551905306,6092683716137124135,5772206572679980016279⟩⟩,⟨26389453039272192422539838,897899276,[(346886,485907275)]⟩⟩ Kq
theorem nAw1:Vault19.Window 3 26 17 103770000000000000 1 4122297 4807964 132178 165429 ⟨10000,61752115312,15020,60319080000,2133172784,14684⟩:=
 nlB6
theorem nq9S:Broad19.Jet.Tariff.Valid 26 9 ⟨17,1462,2800,922,0,1298,0,15020,2160360000⟩:=
 ⟨nr0J,by decide,by decide,by decide⟩
theorem nB8o:Track19 3 26 17 103770000000000000 4122297 4807964 9 11 ⟨17,1462,2800,922,0,1298,0,15020,2160360000⟩:=
 nB8n.next (m:=165429) (n:=9) Kq nq9S Kq nAw1
theorem noz2:Paid 3 26 17 103770000000000000 4122297 4807964 9 11:=
 nB8o.done (by decide) Kq
theorem na8u:Slide19.Info 2 1 17 26 17 103770000000000000 101132801265 ⟨17,50,29,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101132801265,88277,224,3784201,475600⟩) Kq
end Aster71.Contact.Piece19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Piece19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nly6:Vault19.Window 3 26 17 103770000000000000 0 3431870 4122296 0 0 ⟨10000,77604374680,17678,64170845486,0,0⟩:=
 Vault19.buy na8u ⟨⟨754248,306056,1299052,609959,2344,0,⟨14149591500763263865638,174956301018675345178,0⟩⟩,⟨64410297234800728570762268,1428650500,[(289052,485527670),(578105,956739991)]⟩⟩ Kq
theorem nly7:Vault19.Window 3 26 17 103770000000000000 0 4122297 4465130 0 0 ⟨10000,77604374680,17678,64170845486,0,0⟩:=
 Vault19.buy na8u ⟨⟨779689,316740,1137241,662981,3522,0,⟨18722306872752585723598,113699611950124094908,0⟩⟩,⟨48134039850131251341911968,1258494083,[(112178,252076541),(196312,317740299),(280446,397675722),(392625,553947569),(504804,710440651),(645027,906138305)]⟩⟩ Kq
theorem nly8:Vault19.Window 3 26 17 103770000000000000 0 4465131 4636547 0 0 ⟨10000,77604374680,17678,64170845486,0,0⟩:=
 Vault19.buy na8u ⟨⟨754248,312500,1137241,651674,3696,0,⟨17730069473796574579182,84832728345151213564,0⟩⟩,⟨40324624663190716275336323,1216994184,(Aster71.Swell.naa6 17 51081 218023710 13687810 34054 0 42569 992262233207 0x165e7aae4c5fdefb3e02538b19404d014f8864ee86953beddf7390d989b0d08e6fb65f07bf7f6eb7bd0caacc5493ef0c22d1798f413acdf251ec32eedce9720864cd24e377bf693e7a015f14b0b66a244aa6d39241)⟩⟩ Kq
theorem nly9:Vault19.Window 3 26 17 103770000000000000 0 4636548 4679402 0 0 ⟨10000,77604374680,17678,64170845486,0,0⟩:=
 Vault19.buy na8u ⟨⟨764344,316740,1122019,659401,3674,0,⟨18739183918784488683126,90680778286531093528,0⟩⟩,⟨41652954884067124411341893,1239956119,(Aster71.Swell.naa6 27 37392 214577064 7983555 21367 0 42736 628408264064 0x49f4d4085cf8b7eb27a28894a4cae2d40aa475a2f79f4de05e6e776d53989fde9c16d40cd3409696277b1c84456e06b737999ce93c454abdc9ed3d9199f761d16175d45ba51c3178999b2d53a874b762b79413ae1276a5a12bbb12d1dc1ada2185de6d96d3426893a9d8b6653ec08c2764e4aa65eb47027adb6441562a9b2774a8ca4c1df)⟩⟩ Kq
theorem nlz0:Vault19.Window 3 26 17 103770000000000000 0 4679403 4722256 0 0 ⟨10000,77604374680,17678,64170845486,0,0⟩:=
 Vault19.buy na8u ⟨⟨772464,320105,1098882,679494,4169,0,⟨20555456576463628759950,59534209647517024843,0⟩⟩,⟨41481861038301328517063105,1216458254,(Aster71.Swell.naa6 43 28342 208624394 4416654 14171 282969 35429 513355049865 0x1ae94961020d21cf21783a9cd4018cc44f9e3c450940dd09c8dcc52870e4dfb2d9d5f9e89ffc4d39e282096c2ad2dfb52a2b311fadb0a56d2185d2e8ddc1c56d52c18f1617d47b54fe3c07ff9f182882fb4a8a3af57be94e0d950e27278c8805c262ecced048a5855aa8bdb920202f7780f533381240bec20990082bb30be227ba7ce43ba65a15d2f12a0ebd70869461ace77807d96a3edf3382b741fbe618a9bbb12775be9fc317e85ab5e1d76d32e82ea9f82731388cac4fd7cfcdd800ca0b265b54c97ad915da06e0585c58809c06741)⟩⟩ Kq
theorem nlz1:Vault19.Window 3 26 17 103770000000000000 0 4722257 4765110 0 0 ⟨10000,77604374680,17678,64170845486,0,0⟩:=
 Vault19.buy na8u ⟨⟨758118,316740,1054889,688571,4859,0,⟨20937064935601720897372,1282921636984721598,0⟩⟩,⟨38038984240113135779703559,1162425291,(Aster71.Swell.naa6 43 28044 202628845 4215888 14022 684794 35058 500352473772 0x8ee01964ab62f439e890a7c0967588b9e0d78d977a19285eb0c7fcc5a4e38946eb55e0f4f14d257d81177d2b7773e75126938b89791f4ee4784f92b2bf68b7598d002a4dc5352134c15ca32fe4410e991143106102916bbb76f4e7e88850ae594d5ce3fb2752f45ba9de4f03b2d0de9adb598161c53240a84afd7fd204a52849a8216645da8cdba80e29fdf76962a850210b62b8011e89ae2b90e81f008317bcd1bb1b827803c66996ab2b99c933ba2c9c7756e16cd1ba56ce0247f441d9b7789bb7bb3cc3cdf5006cb67fd5003c6ecc68)⟩⟩ Kq
theorem nlz2:Vault19.Window 3 26 17 103770000000000000 0 4765111 4807964 0 0 ⟨10000,77604374680,17678,64170845486,0,0⟩:=
 Vault19.buy na8u ⟨⟨754113,316740,1049256,687148,4872,0,⟨20836582610303577012498,0,0⟩⟩,⟨37880108837601533781189977,1161349840,(Aster71.Swell.naa6 35 31550 202388075 5669100 14022 1914872 42069 651670854156 0x3014400e16654bb3c936680a17581b1ecc77c48c8c1be4713dd6ebd2d5975ee64d3bb0c2de74f9c23501afa51aaccdddc72860e11ebc21c07f1c0363e5efc67acfaed71a08581f259875acfaa6dcd5613ccc2b097f2eb5c26d7babf39d10fc0b4d86145d77fc50234263d437af23c103002d6192266bb68f440f3c9a139342108449497bebd6b4efe3ac29e4a9e04a316c73ae5faf048be245883204cd4b67e383f55910589c49f83e8d0685)⟩⟩ Kq
theorem nAv0:Vault19.Window 3 26 17 103770000000000000 0 3431870 4807964 0 0 ⟨10000,77604374680,17678,64170845486,0,0⟩:=
 (Vault19.Window.joinL nly6 (Vault19.Window.joinL nly7 (Vault19.Window.joinL nly8 (Vault19.Window.joinL nly9 (Vault19.Window.joinL nlz0 (Vault19.Window.joinL nlz1 nlz2))))))
theorem nq9H:Broad19.Jet.Tariff.Valid 26 12 ⟨14,0,5402,0,446,1384,0,17678,2336683249⟩:=
 ⟨nr0K,by decide,by decide,by decide⟩
theorem nB8d:Track19 3 26 17 103770000000000000 3431870 4807964 12 17 ⟨14,0,5402,0,446,1384,0,17678,2336683249⟩:=
 beginAll (n:=12) nq9H Kq nAv0
theorem noy7:Paid 3 26 17 103770000000000000 3431870 4807964 12 17:=
 nB8d.done (by decide) Kq
theorem ns77:Vault19.Item 3 26 17 103770 4807964:=
 Vault19.conclude (by decide) (by decide) (by decide) (((noy8.span noy9).join (noz0.join ((noz1.span noz2).join noy7)))).pay
theorem nl8m:SlideBounds19.ResidualFrom 3 26 17 103770 4807964:=
 ns77.discharge (by decide)
end Aster71.Contact.Piece19
end
end
section
/-! All sizes on the last weight level share a single set of physical rows. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
noncomputable section
namespace Aster71.Contact.Joint19
open Finset Swell MarkMove18 Disc18 Broad19.Jet
variable{dep b u W r i j m n t c w k:ℕ}{v v':Broad19.Jet.Tariff}
def costPeak(b u n:ℕ)(v:Broad19.Jet.Tariff):Bool:=(List.range (u+1)).all fun t=>
 decide ((u+2)/3≤t→(v.base b u t).g+(v.base b u n).h≤(v.base b u n).g+(v.base b u t).h)
theorem broad(hm:(u+2)/3≤t)(hu:t≤u)(h:costPeak b u n v=true)
  (q:Vault19.Window dep b u W r i j m k (v.rule b u n c w)):
  Window (VaultPlan dep b u W) b u W r i j m k (v.rule b u t c w):=by
 intro L h₀ x s U hf hh hl hr hm' hn hd hg
 apply q L h₀ x s U hf hh hl hr hm' hn hd
 unfold costPeak at h
 have ha:=of_decide_eq_true (List.all_eq_true.mp h t (List.mem_range.mpr (by omega))) hm
 have hs:(v.base b u t).f=(v.base b u n).f:=rfl
 simp only[Rule.Holds,Broad19.Jet.Tariff.rule,hs] at hg ⊢
 exact⟨by omega,hg.2⟩
def Track19(dep b u W i j:ℕ)(v:Broad19.Jet.Tariff):Prop:=
 ∀t,(u+2)/3≤t→t≤u→ Start (VaultPlan dep b u W) b u W i j t v
theorem wide(hx:v.Valid b ((u+2)/3))(ht:(u+2)/3≤t):v.Valid b t:=
 ⟨hx.net,by have:=hx.fits;omega,hx.scale,hx.height⟩
theorem beginAll(hv:v.Valid b ((u+2)/3))(hp:costPeak b u n v=true)
  (h:Vault19.Window dep b u W 0 i j 0 0 (v.rule b u n 0 0)):
  Track19 dep b u W i j v:=by
 intro t hl hr
 exact begin_rate (wide hv hl) (broad hl hr hp h)
theorem Track19.next(ha:Track19 dep b u W i j v)
  (hb:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (hv:v'.Valid b ((u+2)/3))(hp:costPeak b u n v'=true)
  (h:Vault19.Window dep b u W 1 i j 132178 m (v'.rule b u n v.c v.w)):
  Track19 dep b u W i j v':=by
 intro t hl hr
 exact(ha t hl hr).step hb (wide hv hl) (broad hl hr hp h)
theorem Track19.done(ha:Track19 dep b u W i j v)
  (hw:10000≤v.w)(hc:10000*(262144-178286+132178)≤v.c):
  Vault19.Low dep b u W i j:=by
 exact Broad19.Jet.pack (b:=b) (u:=u) (W:=W) (i:=i) (j:=j)
  (policy:=VaultPlan dep b u W) (fun t hl hr=>(ha t hl hr).done hw hc)
end Aster71.Contact.Joint19
end
end
section
section
/-! The six local estimates at all weights. No degree condition
on the last coordinate is needed. A 'Goal' is an arbitrary payment condition
indexed by (L,h,x,s,U,r) where x is the height of an optional linear mark.
The unmarked case is available directly through upper. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise


namespace Broad19.Tall


open Scalar7109.Discs DiscMark18
variable {k : Type} [Field k] [CharP k 2130706433] {ρ : K →+* k} {fam : Family} {H : Form k}
  {b u W d i j n a r p o f g w c L h t m s : ℕ}

structure Tariff where
  dim : ℕ
  a : ℕ
  r : ℕ
  p : ℕ
  o : ℕ
  f : ℕ
  g : ℕ
  w : ℕ
  c : ℕ

namespace Tariff
variable {v : Tariff}
structure Valid (b n : ℕ) (v : Tariff) : Prop where
  net : Hexa18.Net 132178 v.dim v.a v.r v.p v.o v.f v.g v.w v.c
  fits : b ≤ v.dim+n
  scale : BoxOrder19.norm v.a v.r v.p v.o v.f v.g=10000
  height : v.w*132178≤v.c

def Cap (ρ : K →+* k) (fam : Family) (P : Scalar7109.Discs.Biv k) (v : Tariff) : Prop :=
  LineCap (grid ρ) (word ρ fam) 132178 0 10000 v.w v.c P

def base (b u n : ℕ) (v : Tariff) := bar b u n v.a v.r v.p v.o v.f v.g v.w v.c

def rule (b u n c w : ℕ) (v : Tariff) : Rule :=
  ⟨10000,(v.base b u n).h,(v.base b u n).f,(v.base b u n).g,c,w⟩

def Price (b u n L h s : ℕ) (v : Tariff) : Prop :=
  10000*s+((v.base b u n).h+(v.base b u n).f*(h*b)) ≤
   (v.base b u n).g+(v.base b u n).f*(L+1107*b)

theorem scale_base (hv : v.Valid b n) : (v.base b u n).c=10000 := by
  exact hv.scale

theorem apply_cost {ν : Shape} {μ : I → ℕ} (hcost : Handles ρ fam H μ u ν)
    (hh : h≤1107) (hv : v.Valid H.totalDegree ν.degree)
    (hc : v.Cap ρ fam (fiber H ν)) :
    v.Price H.totalDegree u ν.degree (altitude (131071+h) H) h (∑ i, μ i) := by
  have hline : Hexa18.Line (grid ρ) (word ρ fam) 132178 v.a v.r v.p v.o v.f v.g v.w v.c
      (fiber H ν) := by
    unfold Hexa18.Line
    change LineCap _ _ _ 0 (BoxOrder19.norm _ _ _ _ _ _) _ _ _
    rw [hv.scale]
    exact hc
  have hu : (v.base H.totalDegree u ν.degree).Pays (altitude 132178 H) (∑ i, μ i) :=
    hcost hv.net hv.fits hline hv.height
  unfold AffineBar.Pays at hu
  rw [scale_base hv] at hu
  have hd := Nat.mul_le_mul_left (v.base H.totalDegree u ν.degree).f (pole_gap H hh)
  rw [Nat.mul_add,Nat.mul_add] at hd
  unfold Price
  rw [Nat.mul_add _ (altitude _ _)]
  omega
end Tariff

variable {v v' : Tariff}
def Desk (ρ : K →+* k) (fam : Family) (P : Scalar7109.Discs.Biv k)
    (b u n L h s : ℕ) : Prop :=
  ∀ v : Tariff, v.Valid b n → v.Cap ρ fam P → v.Price b u n L h s


theorem upper {E : Type} [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP E 2130706433]
    {μ : I → ℕ} (hh : H≠0) (hx : Raw.index H=u)
    (hm : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (ht : h≤1107) :
    ∃ n : ℕ, (u+2)/3≤n ∧ n≤u ∧ n≤H.totalDegree ∧
      ∃ P : Scalar7109.Discs.Biv k, Desk ρ fam P H.totalDegree u n
         (altitude (131071+h) H) h (∑ i,μ i) := by
  obtain ⟨ν,hn,hn',h₀,hc⟩ := basis (E:=E) hh hx hm
  exact ⟨_,hn,hn',h₀,fiber H ν,fun _ hv hl => Tariff.apply_cost hc ht hv hl⟩

theorem Desk.basic {P : Scalar7109.Discs.Biv k}
    (hp : Desk ρ fam P b u n L h s) (fit : Fits fam 132178)
    (hv : v.Valid b n) (hw : 10000≤v.w) (hc : 10000*(262144-178286+132178)≤v.c) :
    v.Price b u n L h s := by
  exact hp v hv ((BoxTiny19.fits_data ρ fit).lineCap (grid_inj ρ) IRSProfile.card_index
    (by rwa [zero_add]) (by rwa [zero_add]) P)

theorem Desk.marked {P : Scalar7109.Discs.Biv k}
    (hp : Desk ρ fam P b u n L h s) (fit : Fits fam 132178)
    (hv : v.Valid b n) :
    v.Price b u n L h s ∨
      ∃ (x : ℕ) (χ : I → ℕ), 132178≤x ∧ (∀ i,χ i≤1) ∧ Mark ρ fam χ x ∧
        v.c+v.w*x < 10000*(∑ i,χ i)+v.w*132178 ∧ (∑ i,χ i)≤262144 := by
  by_cases hcap : v.Cap ρ fam P
  · exact .inl (hp v hv hcap)
  obtain ⟨Q,hQ,hg,hr⟩ := marked_fail hcap
  rw [Nat.zero_add] at hr
  have ho : 132178≤height 132178 Q := by
    simpa only [hg,mul_one] using height_floor hQ.ne_zero 132178
  refine .inr ⟨_,_,ho,agree_le hQ hg _ _,linear_mark hQ hg fit ρ,?_,
    agree_total_le IRSProfile.card_index hQ hg (grid ρ) (word ρ fam)⟩
  exact lt_of_eq_of_lt (Nat.add_comm ..) hr

abbrev Goal := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
variable {policy : Goal}
def Window (policy : Goal) (b u W r i j m n : ℕ) (z : Rule) :=
  Range b i j m n z (fun L h x s U => policy L h x s U r)

def Stock (policy : Goal) {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (b u W L h s : ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ Mark ρ fam χ n ∧
    policy L h n s (∑ i, χ i) r

def Low (policy : Goal) (b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : Form k) (h : ℕ) (μ : I → ℕ),
    Atom F H → Fits fam 132178 → H.totalDegree=b → Raw.index H=u →
    (∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) →
    924 ≤ h → h ≤ 1107 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    Stock policy ρ fam b u W (altitude (131071+h) H) h (∑ i, μ i)



def Start (policy : Goal) (b u W i j n : ℕ) (v : Tariff) : Prop :=
  ∀ (k : Type) [Field k] [CharP k 2130706433] (ρ : K →+* k) (fam : Family)
    (P : Scalar7109.Discs.Biv k) (L h s : ℕ), Fits fam 132178 →
    924 ≤ h → h≤1107 → i≤L → L≤j → (131071+h)*b ≤ L →
    Desk ρ fam P b u n L h s → v.Cap ρ fam P → Stock policy ρ fam b u W L h s

theorem begin_rate (hv : v.Valid b n)
    (hw : Window policy b u W 0 i j 0 0 (v.rule b u n 0 0)) :
    Start policy b u W i j n v := by
  intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
  exact ⟨0,0,fun _ => 0,fun _ => le_rfl,unmarked ρ fam,
    hw _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp [Tariff.rule]⟩⟩

theorem Start.step (hprev : Start policy b u W i j n v)
    (hb : 10000*262144+v.w*132178≤v.c+v.w*(m+1))
    (hv : v'.Valid b n)
    (hw : Window policy b u W 1 i j 132178 m (v'.rule b u n v.c v.w)) :
    Start policy b u W i j n v' := by
  intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
  by_cases hcap : v.Cap ρ fam P
  · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
  obtain ⟨Q,hQ,hg,hr⟩ := marked_fail hcap
  rw [Nat.zero_add] at hr
  have ho : 132178≤height 132178 Q := by
    simpa only [hg,mul_one] using height_floor hQ.ne_zero 132178
  have hu := agree_total_le IRSProfile.card_index hQ hg (grid ρ) (word ρ fam)
  have hn : height 132178 Q≤m := by
    by_contra! h
    have hy := Nat.mul_le_mul_left v.w (show m+1≤height 132178 Q from h)
    omega
  exact ⟨1,_,_,agree_le hQ hg _ _,linear_mark hQ hg fit ρ,
    hw _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩

def Done (policy : Goal) (b u W i j n : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [CharP k 2130706433] (ρ : K →+* k) (fam : Family)
    (P : Scalar7109.Discs.Biv k) (L h s : ℕ), Fits fam 132178 →
    924 ≤ h → h≤1107 → i≤L → L≤j → (131071+h)*b ≤ L →
    Desk ρ fam P b u n L h s → Stock policy ρ fam b u W L h s

theorem Start.done (hprev : Start policy b u W i j n v)
    (hw : 10000≤v.w) (hc : 10000*(262144-178286+132178)≤v.c) :
    Done policy b u W i j n := by
  intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
  exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
    ((BoxTiny19.fits_data ρ fit).lineCap (grid_inj ρ) IRSProfile.card_index (by rwa [zero_add]) (by rwa [zero_add]) P)

theorem Done.join (h₁ : Done policy b u W i t n) (h₂ : Done policy b u W (t+1) j n) : Done policy b u W i j n := by
  intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
  by_cases h : L≤t
  · exact h₁ k ρ fam P L _ s fit hf hh hi h hd hq
  exact h₂ k ρ fam P L _ s fit hf hh (by omega) hj hd hq

theorem pack
    (hp : ∀ n, (u+2)/3 ≤ n → n ≤ u → Done policy b u W i j n) : Low policy b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hx hm hs ht hi hj
  obtain ⟨ν,hn,hn',_,hh⟩ := basis (E:=E) ha.prime.ne_zero hx hm
  subst b
  exact hp ν.degree hn hn' k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
    (altitude_degree _ ha.prime.ne_zero) (fun _ hv hc => Tariff.apply_cost hh ht hv hc)

end Broad19.Tall
end Aster71.Contact
end
end
section
/-! All sizes on the last weight level share a single set of physical rows. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
noncomputable section
namespace Aster71.Contact.Extra19
open Finset Swell MarkMove18 Disc18 Broad19.Tall
variable{dep b u W r i j m n t c w k:ℕ}{v v':Broad19.Tall.Tariff}
def costPeak(b u n:ℕ)(v:Broad19.Tall.Tariff):Bool:=(List.range (u+1)).all fun t=>
 decide ((u+2)/3≤t→(v.base b u t).g+(v.base b u n).h≤(v.base b u n).g+(v.base b u t).h)
theorem broad(hm:(u+2)/3≤t)(hu:t≤u)(h:costPeak b u n v=true)
  (q:Vault19.Window dep b u W r i j m k (v.rule b u n c w)):
  Window (VaultPlan dep b u W) b u W r i j m k (v.rule b u t c w):=by
 intro L h₀ x s U hf hh hl hr hm' hn hd hg
 apply q L h₀ x s U hf hh hl hr hm' hn hd
 unfold costPeak at h
 have ha:=of_decide_eq_true (List.all_eq_true.mp h t (List.mem_range.mpr (by omega))) hm
 have hs:(v.base b u t).f=(v.base b u n).f:=rfl
 simp only[Rule.Holds,Broad19.Tall.Tariff.rule,hs] at hg ⊢
 exact⟨by omega,hg.2⟩
def Track19(dep b u W i j:ℕ)(v:Broad19.Tall.Tariff):Prop:=
 ∀t,(u+2)/3≤t→t≤u→ Start (VaultPlan dep b u W) b u W i j t v
theorem wide(hx:v.Valid b ((u+2)/3))(ht:(u+2)/3≤t):v.Valid b t:=
 ⟨hx.net,by have:=hx.fits;omega,hx.scale,hx.height⟩
theorem beginAll(hv:v.Valid b ((u+2)/3))(hp:costPeak b u n v=true)
  (h:Vault19.Window dep b u W 0 i j 0 0 (v.rule b u n 0 0)):
  Track19 dep b u W i j v:=by
 intro t hl hr
 exact begin_rate (wide hv hl) (broad hl hr hp h)
theorem Track19.next(ha:Track19 dep b u W i j v)
  (hb:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (hv:v'.Valid b ((u+2)/3))(hp:costPeak b u n v'=true)
  (h:Vault19.Window dep b u W 1 i j 132178 m (v'.rule b u n v.c v.w)):
  Track19 dep b u W i j v':=by
 intro t hl hr
 exact(ha t hl hr).step hb (wide hv hl) (broad hl hr hp h)
theorem Track19.done(ha:Track19 dep b u W i j v)
  (hw:10000≤v.w)(hc:10000*(262144-178286+132178)≤v.c):
  Vault19.Low dep b u W i j:=by
 exact Broad19.Tall.pack (b:=b) (u:=u) (W:=W) (i:=i) (j:=j)
  (policy:=VaultPlan dep b u W) (fun t hl hr=>(ha t hl hr).done hw hc)
end Aster71.Contact.Extra19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Extra19
open Swell MarkMove18 Disc18 Broad19.Tall
theorem nq7p:Hexa18.Net 132178 19 3187 2723 862 500 622 0 15207 2101627188:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:14+1≤ i
 · exact Hexa18.Shift19.pitch (t:=14) (by decide+kernel) hi hz
 have hl:i≤14:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2968,3223,34064,2,by decide+kernel⟩
 · exact⟨15879,8828,174726,9,by decide+kernel⟩
 · exact⟨5000,0,69121,3,by decide+kernel⟩
 · exact⟨8904,367,152552,6,by decide+kernel⟩
 · exact⟨1250,0,29648,1,by decide+kernel⟩
 · exact⟨1000,0,35898,1,by decide+kernel⟩
 · exact⟨4707,0,189745,5,by decide+kernel⟩
 · exact⟨2500,0,126815,3,by decide+kernel⟩
 · exact⟨5000,0,339235,7,by decide+kernel⟩
 · exact⟨4707,0,358573,7,by decide+kernel⟩
 · exact⟨625,0,54687,1,by decide+kernel⟩
 · exact⟨5000,0,548406,9,by decide+kernel⟩
theorem nq7q:Hexa18.Net 132178 19 2324 3733 545 393 820 0 15885 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:17+1≤ i
 · exact Hexa18.Shift19.pitch (t:=17) (by decide+kernel) hi hz
 have hl:i≤17:=by omega
 interval_cases i
 · exact⟨4509,0,10982,1,by decide+kernel⟩
 · exact⟨1365,2063,17270,1,by decide+kernel⟩
 · exact⟨4509,3988,62946,3,by decide+kernel⟩
 · exact⟨4095,1396,77808,3,by decide+kernel⟩
 · exact⟨30594,7255,603080,22,by decide+kernel⟩
 · exact⟨1250,0,31097,1,by decide+kernel⟩
 · exact⟨5491,0,174460,5,by decide+kernel⟩
 · exact⟨15885,0,610008,16,by decide+kernel⟩
 · exact⟨2500,0,133514,3,by decide+kernel⟩
 · exact⟨5491,0,329583,7,by decide+kernel⟩
 · exact⟨5000,0,359043,7,by decide+kernel⟩
 · exact⟨625,0,57899,1,by decide+kernel⟩
 · exact⟨5491,0,533151,9,by decide+kernel⟩
 · exact⟨5000,0,581760,9,by decide+kernel⟩
 · exact⟨500,0,71140,1,by decide+kernel⟩
 · exact⟨15885,0,2293212,32,by decide+kernel⟩
end Aster71.Contact.Extra19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Extra19
open Swell MarkMove18 Disc18 Broad19.Tall
theorem na8r:Slide19.Info 2 1 13 24 13 97047000000000000 95967340436 ⟨13,46,21,1,2,88304⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨95967340436,88304,263,4437911,344400⟩) Kq
theorem nlp6:Vault19.Window 3 24 13 97047000000000000 0 3167880 3800953 0 0 ⟨10000,54410299344,15207,53038116572,0,0⟩:=
 Vault19.buy na8r ⟨⟨729637,304345,1137241,597401,2818,0,⟨10391866212434896212154,168005527591783499536,0⟩⟩,⟨22407050190789354470191146,832086176,(Aster71.Swell.naa6 10 54951 157475978 28085543 36634 0 45794 1057147208754 0xacd22969cca61acdeede0a204b74843b22e1b750b8cdf8d33ae04c6bfede3bc92361606cd1757d73c6460b7b990719789f0a)⟩⟩ Kq
theorem nlp7:Vault19.Window 3 24 13 97047000000000000 0 3800954 3958124 0 0 ⟨10000,54410299344,15207,53038116572,0,0⟩:=
 Vault19.buy na8r ⟨⟨729637,308419,1052860,597528,2713,0,⟨10667780378874132473759,178553771251587739487,0⟩⟩,⟨22209912557201448230996785,849206874,(Aster71.Swell.naa6 17 38552 146407831 14895097 25701 0 32129 524044327657 0x38b312b322397b3037d939b12a73705f85494cf333ea81b9fc9069261d36b601d1c5b00cda26ab36061fec81ff9b569b97a092a934c295c46db8af78dfec74d5d62145b75de52fac8d83dc6a26724474fccc31)⟩⟩ Kq
theorem nlp8:Vault19.Window 3 24 13 97047000000000000 0 3958125 4115294 0 0 ⟨10000,54410299344,15207,53038116572,0,0⟩:=
 Vault19.buy na8r ⟨⟨729637,314969,1066953,605313,2944,0,⟨11515128977230891049146,175511044357942537428,0⟩⟩,⟨22709569923924546202334697,858305814,(Aster71.Swell.naa6 44 21326 143391905 3661135 10663 261083 23992 166984176048 0x14880851ec930060ac3dc5bf1be1c2e4ed7f07fdc1a70f4851248142cd5c114fb3994e74a5e6127284855a2ad4cd43f11d85ea9339bb949f11384c4e7e2a6fc0bc4bce44eab2eabf157153fca1382ff9f4f4264080fdd112927286514cb764965fba1b8d4210766a81d45ff203ffc574f6ea8a215b1a5c7c009c882fff380ea16e34a3cea9ea10b7fea43fdaaa0bb0f643c70370325060ec29c5e5daafb57543ede60302ea8d489a614c444c50b3778a58d998bcbd629a83af492137fd42149188ac80c61fa33ccd76b4ae8a51b)⟩⟩ Kq
theorem nlp9:Vault19.Window 3 24 13 97047000000000000 0 4115295 4193879 0 0 ⟨10000,54410299344,15207,53038116572,0,0⟩:=
 Vault19.buy na8r ⟨⟨729637,321235,1133568,651846,4846,0,⟨14713491783402139165425,71075079490631557066,0⟩⟩,⟨24676097345472008614042856,830196295,(Aster71.Swell.naa6 11 48333 155507418 18537762 38667 0 38668 588206595620 0x32fda4cded69a983189246e5173a2371a438456c3fa67e52ee4413127b208b695edb22cca50f2310b5b389554d79713430526aee0d31)⟩⟩ Kq
theorem nlq0:Vault19.Window 3 24 13 97047000000000000 0 4193880 4272464 0 0 ⟨10000,54410299344,15207,53038116572,0,0⟩:=
 Vault19.buy na8r ⟨⟨729637,325535,1126654,683220,6053,0,⟨16930478808839457034350,3605071685996031106,0⟩⟩,⟨25682886034428151271431997,828564254,(Aster71.Swell.naa6 9 58777 159745681 24428711 44082 0 44085 917467394880 0x29a00c5b9a881622373581fcafdc3e8e4104228e45e8aaee04133c3097488f883d8c041ce4280e205d54039b80)⟩⟩ Kq
theorem nlq1:Vault19.Window 3 24 13 97047000000000000 0 4272465 4351049 0 0 ⟨10000,54410299344,15207,53038116572,0,0⟩:=
 Vault19.buy na8r ⟨⟨729637,329951,1110025,686062,6060,0,⟨17658745712823508932181,0,0⟩⟩,⟨27439680438206789763834021,840204643,[(74468,166791307),(134042,206517162),(208510,271296383),(282978,344784104),(357446,423029031),(446808,525326975),(551063,647776250)]⟩⟩ Kq
theorem nlq2:Vault19.Window 3 24 13 97047000000000000 0 4351050 4429634 0 0 ⟨10000,54410299344,15207,53038116572,0,0⟩:=
 Vault19.buy na8r ⟨⟨729637,334367,1095167,688733,6060,0,⟨18220728491112581529371,3992062813897106270,0⟩⟩,⟨28891668197321979836852062,851919434,[(90557,175632953),(158475,226238540),(249033,310222009),(339591,403903368),(430148,506042452),(543345,639068162)]⟩⟩ Kq
theorem nAq5:Vault19.Window 3 24 13 97047000000000000 0 3167880 4429634 0 0 ⟨10000,54410299344,15207,53038116572,0,0⟩:=
 (Vault19.Window.joinL nlp6 (Vault19.Window.joinL nlp7 (Vault19.Window.joinL nlp8 (Vault19.Window.joinL nlp9 (Vault19.Window.joinL nlq0 (Vault19.Window.joinL nlq1 nlq2))))))
theorem nq9g:Broad19.Tall.Tariff.Valid 24 5 ⟨19,3187,2723,862,500,622,0,15207,2101627188⟩:=
 ⟨nq7p,by decide,by decide,by decide⟩
theorem nB7M:Track19 3 24 13 97047000000000000 3167880 4429634 ⟨19,3187,2723,862,500,622,0,15207,2101627188⟩:=
 beginAll (n:=5) nq9g Kq nAq5
theorem nm2o:Slide19.Info 2 1 13 24 13 97047000000000000 95967340436 ⟨13,46,21,1,2,88304⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨95967340436,88304,263,4437911,344400⟩) Kq
theorem nlq3:Vault19.Window 3 24 13 97047000000000000 1 3167880 4429634 132178 166360 ⟨10000,58510402544,15885,55076200000,2101627188,15207⟩:=
 Vault19.buy nm2o ⟨⟨554435,248963,1936602,636984,4645,26,⟨9045235894934192262654,9731658472724203220,3615819867133899788431⟩⟩,⟨15256914631811867922277464,634738043,[(269709,347003828)]⟩⟩ Kq
theorem nAq6:Vault19.Window 3 24 13 97047000000000000 1 3167880 4429634 132178 166360 ⟨10000,58510402544,15885,55076200000,2101627188,15207⟩:=
 nlq3
theorem nq9h:Broad19.Tall.Tariff.Valid 24 5 ⟨19,2324,3733,545,393,820,0,15885,2160360000⟩:=
 ⟨nq7q,by decide,by decide,by decide⟩
theorem nB7N:Track19 3 24 13 97047000000000000 3167880 4429634 ⟨19,2324,3733,545,393,820,0,15885,2160360000⟩:=
 nB7M.next (m:=166360) (n:=7) Kq nq9h Kq nAq6
theorem nox3:Vault19.Low 3 24 13 97047000000000000 3167880 4429634:=
 nB7N.done (by decide) Kq
theorem ns7L:Vault19.Item 3 24 13 97047 4429634:=
 Vault19.conclude (by decide) (by decide) (by decide) nox3
theorem nl70:SlideBounds19.ResidualFrom 3 24 13 97047 4429634:=
 ns7L.discharge (by decide)
end Aster71.Contact.Extra19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Extra19
open Swell MarkMove18 Disc18 Broad19.Tall
theorem nq7r:Hexa18.Net 132178 20 3160 2297 658 491 912 0 14849 2081503974:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:14+1≤ i
 · exact Hexa18.Shift19.pitch (t:=14) (by decide+kernel) hi hz
 have hl:i≤14:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1570,1394,16860,1,by decide+kernel⟩
 · exact⟨16926,7432,168444,9,by decide+kernel⟩
 · exact⟨5000,0,68074,3,by decide+kernel⟩
 · exact⟨4358,0,76772,3,by decide+kernel⟩
 · exact⟨14849,0,352207,12,by decide+kernel⟩
 · exact⟨1000,0,35286,1,by decide+kernel⟩
 · exact⟨4358,0,199102,5,by decide+kernel⟩
 · exact⟨14849,0,753011,18,by decide+kernel⟩
 · exact⟨5000,0,333892,7,by decide+kernel⟩
 · exact⟨14849,0,1107349,22,by decide+kernel⟩
 · exact⟨14849,0,1301526,24,by decide+kernel⟩
 · exact⟨5000,0,539226,9,by decide+kernel⟩
theorem nq7s:Hexa18.Net 132178 20 2730 3733 951 393 414 0 15885 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:13+1≤ i
 · exact Hexa18.Shift19.pitch (t:=13) (by decide+kernel) hi hz
 have hl:i≤13:=by omega
 interval_cases i
 · exact⟨4509,0,10982,1,by decide+kernel⟩
 · exact⟨1365,2063,17270,1,by decide+kernel⟩
 · exact⟨4509,3988,62946,3,by decide+kernel⟩
 · exact⟨4095,1396,77808,3,by decide+kernel⟩
 · exact⟨30594,7255,603080,22,by decide+kernel⟩
 · exact⟨1250,0,31097,1,by decide+kernel⟩
 · exact⟨5491,0,174460,5,by decide+kernel⟩
 · exact⟨15885,0,610008,16,by decide+kernel⟩
 · exact⟨2500,0,133514,3,by decide+kernel⟩
 · exact⟨5491,0,329334,7,by decide+kernel⟩
 · exact⟨5000,0,358303,7,by decide+kernel⟩
 · exact⟨625,0,57704,1,by decide+kernel⟩
end Aster71.Contact.Extra19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Extra19
open Swell MarkMove18 Disc18 Broad19.Tall
theorem nco0:Slide19.Info 2 1 13 25 13 97734000000000000 96594764270 ⟨13,48,21,1,2,88318⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨96594764270,88318,285,4823817,344400⟩) Kq
theorem nls3:Vault19.Window 4 25 13 97734000000000000 0 3299875 3890759 0 0 ⟨10000,54779895810,14849,54737279480,0,0⟩:=
 Vault19.buy nco0 ⟨⟨729637,294079,1137241,588201,2345,0,⟨9402236136052522651068,173032650153952604088,0⟩⟩,⟨19831998443293789586036408,831170514,(Aster71.Swell.naa6 33 22756 153070901 5398741 11378 1647834 26550 305976032550 0x8971ffdeedb3deed812fa6b2883a9080f4856ee51309b9dd4bd80443f18fb33322b9043420601708bf232098ecadac6b45bf90bc25dd1ebeba9d7ef9c4f0fca1e0432dcb6c29a2ff39883b4210671b987abcfc7a229b6fe45b58f860c5e17fe4e73d22875f65b7c250fa38768529f3b5f0ef45b2a1c4ff822840901a74a950bdee5bb51dfd1116522b02de19e0c678827203b19f9167c32bacacc66ebdf)⟩⟩ Kq
theorem nls4:Vault19.Window 4 25 13 97734000000000000 0 3890760 4183914 0 0 ⟨10000,54779895810,14849,54737279480,0,0⟩:=
 Vault19.buy nco0 ⟨⟨729637,314611,1005477,594764,2459,0,⟨10900233985037182662486,202232983234334950078,0⟩⟩,⟨22975206942736731112402703,888412209,(Aster71.Swell.naa6 24 28402 145521686 7015613 16230 1038501 36518 616333969202 0xf8ac919ad418df9c2ad232593d52b07ba78bb01ddcf8b2152a05660fe9b2e9ee6a1a148339f4ed75e5fdd1211f1c73a204fd107f0515fb73258c694b5f08013ba1bf434ecdb3b357de2539847e84efb269633136ca4b7d4de3cbe205fc34939d70a9afa2311bd883c7bb7b31e34b07f6eba18c1beff)⟩⟩ Kq
theorem nls5:Vault19.Window 4 25 13 97734000000000000 0 4183915 4477069 0 0 ⟨10000,54779895810,14849,54737279480,0,0⟩:=
 Vault19.buy nco0 ⟨⟨729637,325223,970378,597413,2404,0,⟨11674549828940718729015,225806284168161975051,0⟩⟩,⟨25718306135290867121016043,926537136,(Aster71.Swell.naa6 13 39147 148235446 20422712 29360 2422462 48935 1376070208080 0x127b2f566f2b7b57172994916b72bf56b6deb9dc386b9e51f86104e038f5af032292e7fbfbd1781f09dd38654c513122323e42c65622d13e52c00b20c9da3bb6a1dd)⟩⟩ Kq
theorem nAs3:Vault19.Window 4 25 13 97734000000000000 0 3299875 4477069 0 0 ⟨10000,54779895810,14849,54737279480,0,0⟩:=
 (Vault19.Window.joinL nls3 (Vault19.Window.joinL nls4 nls5))
theorem nq9p:Broad19.Tall.Tariff.Valid 25 5 ⟨20,3160,2297,658,491,912,0,14849,2081503974⟩:=
 ⟨nq7r,by decide,by decide,by decide⟩
theorem nB7V:Track19 4 25 13 97734000000000000 3299875 4477069 ⟨20,3160,2297,658,491,912,0,14849,2081503974⟩:=
 beginAll (n:=5) nq9p Kq nAs3
theorem nm2B:Slide19.Info 2 1 13 25 13 97734000000000000 96594764270 ⟨13,48,21,1,2,88318⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨96594764270,88318,285,4823817,344400⟩) Kq
theorem nls6:Vault19.Window 4 25 13 97734000000000000 1 3299875 4477069 132178 168539 ⟨10000,60610050074,15885,57236560000,2081503974,14849⟩:=
 Vault19.buy nm2B ⟨⟨517840,228028,1936602,567119,4018,22,⟨6025151346911914932681,10888326350955256796,2062146742982463110022⟩⟩,⟨11157677828305239911861943,588131831,[(247030,325802513)]⟩⟩ Kq
theorem nAs4:Vault19.Window 4 25 13 97734000000000000 1 3299875 4477069 132178 168539 ⟨10000,60610050074,15885,57236560000,2081503974,14849⟩:=
 nls6
theorem nq9q:Broad19.Tall.Tariff.Valid 25 5 ⟨20,2730,3733,951,393,414,0,15885,2160360000⟩:=
 ⟨nq7s,by decide,by decide,by decide⟩
theorem nB7W:Track19 4 25 13 97734000000000000 3299875 4477069 ⟨20,2730,3733,951,393,414,0,15885,2160360000⟩:=
 nB7V.next (m:=168539) (n:=7) Kq nq9q Kq nAs4
theorem nox8:Vault19.Low 4 25 13 97734000000000000 3299875 4477069:=
 nB7W.done (by decide) Kq
theorem ns7U:Vault19.Item 4 25 13 97734 4477069:=
 Vault19.conclude (by decide) (by decide) (by decide) nox8
theorem nl79:SlideBounds19.ResidualFrom 3 25 13 97734 4477069:=
 ns7U.discharge (by decide)
end Aster71.Contact.Extra19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Extra19
open Swell MarkMove18 Disc18 Broad19.Tall
theorem nq7v:Hexa18.Net 132178 20 3093 2723 768 500 716 0 15207 2101627188:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:14+1≤ i
 · exact Hexa18.Shift19.pitch (t:=14) (by decide+kernel) hi hz
 have hl:i≤14:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2968,3223,34064,2,by decide+kernel⟩
 · exact⟨15879,8828,174726,9,by decide+kernel⟩
 · exact⟨5000,0,69121,3,by decide+kernel⟩
 · exact⟨8904,367,152552,6,by decide+kernel⟩
 · exact⟨1250,0,29648,1,by decide+kernel⟩
 · exact⟨1000,0,35898,1,by decide+kernel⟩
 · exact⟨4707,0,189745,5,by decide+kernel⟩
 · exact⟨2500,0,126815,3,by decide+kernel⟩
 · exact⟨5000,0,339247,7,by decide+kernel⟩
 · exact⟨15207,0,1100193,22,by decide+kernel⟩
 · exact⟨625,0,54778,1,by decide+kernel⟩
 · exact⟨5000,0,549252,9,by decide+kernel⟩
theorem nq7w:Hexa18.Net 132178 20 2545 3733 766 393 599 0 15885 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:14+1≤ i
 · exact Hexa18.Shift19.pitch (t:=14) (by decide+kernel) hi hz
 have hl:i≤14:=by omega
 interval_cases i
 · exact⟨4509,0,10982,1,by decide+kernel⟩
 · exact⟨1365,2063,17270,1,by decide+kernel⟩
 · exact⟨4509,3988,62946,3,by decide+kernel⟩
 · exact⟨4095,1396,77808,3,by decide+kernel⟩
 · exact⟨30594,7255,603080,22,by decide+kernel⟩
 · exact⟨1250,0,31097,1,by decide+kernel⟩
 · exact⟨5491,0,174460,5,by decide+kernel⟩
 · exact⟨15885,0,610008,16,by decide+kernel⟩
 · exact⟨2500,0,133514,3,by decide+kernel⟩
 · exact⟨5491,0,329334,7,by decide+kernel⟩
 · exact⟨5000,0,358303,7,by decide+kernel⟩
 · exact⟨625,0,57704,1,by decide+kernel⟩
 · exact⟨5491,0,531262,9,by decide+kernel⟩
end Aster71.Contact.Extra19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Extra19
open Swell MarkMove18 Disc18 Broad19.Tall
theorem na9T:Slide19.Info 2 1 16 26 16 102791000000000000 100572543489 ⟨16,50,27,1,2,88288⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨100572543489,88288,240,4064512,442800⟩) Kq
theorem nlx9:Vault19.Window 3 26 16 102791000000000000 0 3431870 4129002 0 0 ⟨10000,59664272844,15207,57761183760,0,0⟩:=
 Vault19.buy na9T ⟨⟨791656,318137,1137241,654377,3029,0,⟨17001730019086708310345,173039007019766850434,0⟩⟩,⟨43156211677002675931591446,1197466134,(Aster71.Swell.naa6 9 70697 221450378 36458376 58914 0 47133 1562052899205 0x17935c17f655a1dcc1eaf95cba690e91a3b38bd24dcfbf69a5bdefe4a6dcc3b75eb57e85e1eae8d61ab7071259f7)⟩⟩ Kq
theorem nly0:Vault19.Window 3 26 16 102791000000000000 0 4129003 4302096 0 0 ⟨10000,59664272844,15207,57761183760,0,0⟩:=
 Vault19.buy na9T ⟨⟨802252,325000,1129695,662663,2977,0,⟨18201682509136876982452,191508245042735826656,0⟩⟩,⟨45774966414340972319819492,1237155041,(Aster71.Swell.naa6 12 60185 219361253 25950193 36111 397380 60186 2084116534794 0x86720899430bc228c63fa58eee47ddf4e17aa8d6d862b2748155118b750d784edc3490ca6e75a2d70ba64cd493b2b913aa431c1594f60278f2e0e864787)⟩⟩ Kq
theorem nly1:Vault19.Window 3 26 16 102791000000000000 0 4302097 4475189 0 0 ⟨10000,59664272844,15207,57761183760,0,0⟩:=
 Vault19.buy na9T ⟨⟨802252,329350,1129695,668192,3081,0,⟨19096561441913324306719,189520147181982103955,0⟩⟩,⟨45770698749914919582012197,1242913106,(Aster71.Swell.naa6 21 41822 212039195 11796412 26138 0 47052 1040401778688 0x50378d488b806a855b62e4690c7beebc2f8b665eb0d69defd459638fa17d4c4510a13e393e3f4a495a3293b399c5fe8aced44433a4433c0da369cd8289c506f874fad89366b82e14776989a44a4f34b771051f73232db6901640b1c7f960f75bc0ea6f1b4b18de3c6c)⟩⟩ Kq
theorem nly2:Vault19.Window 3 26 16 102791000000000000 0 4475190 4648283 0 0 ⟨10000,59664272844,15207,57761183760,0,0⟩:=
 Vault19.buy na9T ⟨⟨818359,340459,1153481,688015,3272,0,⟨21764772678771326998048,200453800763632004286,0⟩⟩,⟨49733271605716510335650629,1271976400,(Aster71.Swell.naa6 50 24825 211458389 3644979 10639 2278523 35466 607551731640 0x2508f1a8c4e5ef6a49efc01667fa0d922f8e16efc3183c8d3909d8b841f69f11278c5afadabfe8b79e669105ecb26153c2b49b6e4198a6437dfbc8beef264a6fed2b9ee1f87ef4629a81dc85c0b2438219b44b31857d6dac701d510dac93a19c729cd21bea658e286dad7ee67728ea66f71673b643399846fd85d339bbf675d32bc5f00833c7c452d270f105138cbb93a61cb57e919005dced2956a3bf98ce41c92ac501619be689a034b4c717af62fdce7d27b4a3046c108103644fb0ad587c92434c3a78c811d4eaf3707cd7960afabd4e9834b8ea635e0cce5c549ab922dd4c8fc40293635e24b2a72edf8b78454d1116692cbb)⟩⟩ Kq
theorem nly3:Vault19.Window 3 26 16 102791000000000000 0 4648284 4734830 0 0 ⟨10000,59664272844,15207,57761183760,0,0⟩:=
 Vault19.buy na9T ⟨⟨802252,340459,1114574,687912,3649,0,⟨22033101360593979556077,156151440608019399677,0⟩⟩,⟨48486875268950613856923434,1231552915,(Aster71.Swell.naa6 15 52378 208228587 19716172 34918 957986 52380 1287087645600 0xa9eb82cdf135866021d7e6c388ebcc402b2ac614db16aaeece4f12822e600d1afc790a326bacea5eb189362724aff764a45ca54424d135c4a6ca6c88b9741e55ecce795b734b327218b93b2)⟩⟩ Kq
theorem nly4:Vault19.Window 3 26 16 102791000000000000 0 4734831 4821376 0 0 ⟨10000,59664272844,15207,57761183760,0,0⟩:=
 Vault19.buy na9T ⟨⟨781060,335962,1091590,676917,3752,0,⟨20800350445654607457325,132549063145730762729,0⟩⟩,⟨44768814684760579763546007,1201633286,(Aster71.Swell.naa6 15 51686 202995264 19136954 34457 800168 51688 1232535456152 0x58bd26bc4e8c3b2dd220347c3f0dccde2c6601ccc3e296197e14f119db8769b8da787f9507c922b2591c32f321e61671779581e1833d1761201e2e787240de967ab5418d81aeb210435c08f)⟩⟩ Kq
theorem nAu8:Vault19.Window 3 26 16 102791000000000000 0 3431870 4821376 0 0 ⟨10000,59664272844,15207,57761183760,0,0⟩:=
 (Vault19.Window.joinL nlx9 (Vault19.Window.joinL nly0 (Vault19.Window.joinL nly1 (Vault19.Window.joinL nly2 (Vault19.Window.joinL nly3 nly4)))))
theorem nq9F:Broad19.Tall.Tariff.Valid 26 6 ⟨20,3093,2723,768,500,716,0,15207,2101627188⟩:=
 ⟨nq7v,by decide,by decide,by decide⟩
theorem nB8b:Track19 3 26 16 102791000000000000 3431870 4821376 ⟨20,3093,2723,768,500,716,0,15207,2101627188⟩:=
 beginAll (n:=6) nq9F Kq nAu8
theorem nm2S:Slide19.Info 2 1 16 26 16 102791000000000000 100572543489 ⟨16,50,27,1,2,88288⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨100572543489,88288,240,4064512,442800⟩) Kq
theorem nly5:Vault19.Window 3 26 16 102791000000000000 1 3431870 4821376 132178 166360 ⟨10000,64149130308,15885,59858000000,2101627188,15207⟩:=
 Vault19.buy nm2S ⟨⟨728807,307621,1469288,799911,4850,29,⟨26553949886758306162943,26700711461115044943,9980305596416708651229⟩⟩,⟨54367621228946300936025123,1034145179,[(410161,519087037)]⟩⟩ Kq
theorem nAu9:Vault19.Window 3 26 16 102791000000000000 1 3431870 4821376 132178 166360 ⟨10000,64149130308,15885,59858000000,2101627188,15207⟩:=
 nly5
theorem nq9G:Broad19.Tall.Tariff.Valid 26 6 ⟨20,2545,3733,766,393,599,0,15885,2160360000⟩:=
 ⟨nq7w,by decide,by decide,by decide⟩
theorem nB8c:Track19 3 26 16 102791000000000000 3431870 4821376 ⟨20,2545,3733,766,393,599,0,15885,2160360000⟩:=
 nB8b.next (m:=166360) (n:=8) Kq nq9G Kq nAu9
theorem noy6:Vault19.Low 3 26 16 102791000000000000 3431870 4821376:=
 nB8c.done (by decide) Kq
theorem ns76:Vault19.Item 3 26 16 102791 4821376:=
 Vault19.conclude (by decide) (by decide) (by decide) noy6
theorem nl8l:SlideBounds19.ResidualFrom 3 26 16 102791 4821376:=
 ns76.discharge (by decide)
end Aster71.Contact.Extra19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Extra19
open Swell MarkMove18 Disc18 Broad19.Tall
theorem nq7x:Hexa18.Net 132178 21 3112 2712 783 498 704 0 15195 2101009592:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:14+1≤ i
 · exact Hexa18.Shift19.pitch (t:=14) (by decide+kernel) hi hz
 have hl:i≤14:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1487,1605,17026,1,by decide+kernel⟩
 · exact⟨15909,8788,174546,9,by decide+kernel⟩
 · exact⟨5000,0,69091,3,by decide+kernel⟩
 · exact⟨8922,325,152312,6,by decide+kernel⟩
 · exact⟨1250,0,29631,1,by decide+kernel⟩
 · exact⟨1000,0,35881,1,by decide+kernel⟩
 · exact⟨4697,0,190010,5,by decide+kernel⟩
 · exact⟨2500,0,126734,3,by decide+kernel⟩
 · exact⟨5000,0,339046,7,by decide+kernel⟩
 · exact⟨15195,0,1100139,22,by decide+kernel⟩
 · exact⟨625,0,54729,1,by decide+kernel⟩
 · exact⟨5000,0,548811,9,by decide+kernel⟩
theorem nq7y:Hexa18.Net 132178 21 2263 3733 487 393 879 0 15885 2160427247:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:18+1≤ i
 · exact Hexa18.Shift19.pitch (t:=18) (by decide+kernel) hi hz
 have hl:i≤18:=by omega
 interval_cases i
 · exact⟨4508,0,10984,1,by decide+kernel⟩
 · exact⟨1366,2063,17268,1,by decide+kernel⟩
 · exact⟨13524,11968,188856,9,by decide+kernel⟩
 · exact⟨4098,1394,77790,3,by decide+kernel⟩
 · exact⟨30588,7265,603180,22,by decide+kernel⟩
 · exact⟨1250,0,31100,1,by decide+kernel⟩
 · exact⟨5492,0,174450,5,by decide+kernel⟩
 · exact⟨15885,0,610072,16,by decide+kernel⟩
 · exact⟨2500,0,133663,3,by decide+kernel⟩
 · exact⟨5492,0,329971,7,by decide+kernel⟩
 · exact⟨5000,0,359491,7,by decide+kernel⟩
 · exact⟨625,0,57963,1,by decide+kernel⟩
 · exact⟨5492,0,533637,9,by decide+kernel⟩
 · exact⟨5000,0,582345,9,by decide+kernel⟩
 · exact⟨500,0,71205,1,by decide+kernel⟩
 · exact⟨15885,0,2295324,32,by decide+kernel⟩
 · exact⟨5000,0,857193,11,by decide+kernel⟩
end Aster71.Contact.Extra19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Extra19
open Swell MarkMove18 Disc18 Broad19.Tall
theorem naN6:Slide19.Info 2 1 16 27 16 102905000000000000 100568199064 ⟨16,52,27,1,2,88302⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨100568199064,88302,260,4389673,442800⟩) Kq
theorem nlB7:Vault19.Window 3 27 16 102905000000000000 0 3563865 3892923 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨830539,330531,1120417,684427,3325,0,⟨20071909317078290865129,192262257967601366691,0⟩⟩,⟨49440815588873571808525638,1237925480,(Aster71.Swell.naa6 12 61209 219877245 25715311 36726 2412515 61210 2244488617390 0x147422f8d37bfa15bad9f68ae5ad76f6b9151be0aff8308c36a1e78658d6cbd9fcdf900a37587d0d97b86c7d685659326384ad0c5427032ec0eaef41b15e)⟩⟩ Kq
theorem nlC7:Vault19.Window 3 27 16 102905000000000000 0 3892924 4054982 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨830539,330531,1120417,688278,3361,0,⟨20460871598996242686024,185925178418883482808,0⟩⟩,⟨48552196820716124216387623,1233903767,(Aster71.Swell.naa6 16 50850 215679991 18969526 33900 0 50852 1202130092560 0x42b400ca4c193be813580c05f2a945f1de5261213d0dd4c90257c101e167780698da06caa7215995a48dd5d5579e450d55f0b8b86d9bb31ef49f9c2a624b6cd4c451df58f44174643b4ce7f9fa9f514ac)⟩⟩ Kq
theorem nlC8:Vault19.Window 3 27 16 102905000000000000 0 4054983 4217040 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨819422,330531,1120417,682109,3317,0,⟨20127055063580364823082,181897270834793571327,0⟩⟩,⟨46474437078223791858157543,1236790320,(Aster71.Swell.naa6 46 27544 210038124 4822717 10329 74853 34432 334043907328 0x1ea3e20f554355bded4741208dafc9b5dd9a7b2daa2cb759de47b2225a45bb3176db65281900963ca23bcbe2a49efb307fe27fc9ed65254a08919f0e6cf0aade6773beab090cd43f479dc75ec0aa8808f7da52f32eebd4a89a3325d01e2a26b2af1392785bbff3893b1a6954dbbecd57b1264bfe1f754a9d47d689d544e32eea7107174ad3c6ab123bfc4100ab8ea5c16b1fa677d6109640a3e550cbb9a32d30388ffddbeb60b2543a7ba06f7104a05e1bb71ff0575a8c9edb9248fd8a2ea9f4470b1d236cada85ec3feea34832edb5195292e480e6bf34f5282d36d9)⟩⟩ Kq
theorem nlC9:Vault19.Window 3 27 16 102905000000000000 0 4217041 4298070 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨814193,330531,1106768,682551,3431,0,⟨20187625552265544793991,171461822702100988133,0⟩⟩,⟨45540215937382520550822995,1223557617,(Aster71.Swell.naa6 45 27544 206642912 4777467 10329 394387 37875 556067645250 0xd5f3020c6a0b3e81e6967a87686ad0807caf56484d47b7b62b6a1d689f5024ca6ab0c58cf12729e3ad5c2ebb505e3a7030be4cfa12692f4791e47a246a0bdfa54a41901b6c5819214e25bb08c433f6a6b332c9a9906d1aa2c418a0f1b354354ed060bb12fdb044fd186a0c426aa2b53967a1abcf3fd3f9f3837d094a74a0fe9bb9073cd20b62fd8e661665616dd1f44d9d93ee44e3836e32400e5bfa0ab6c10fac2ad6b8fc476a8a421988036291647e524ea5912505e7ff1203b16d5181d41e760fd2540c86da58bccd8031add1232700c87511942a700d6e91d32)⟩⟩ Kq
theorem nlD0:Vault19.Window 3 27 16 102905000000000000 0 4298071 4338585 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨820709,334955,1106768,693166,3646,0,⟨21575505831197627373553,159755315893553517196,0⟩⟩,⟨47436326541659596041463573,1223052953,(Aster71.Swell.naa6 29 37217 207561424 8105956 15950 325054 42535 631046792970 0x1b47740673812d3e56ec798f4bde3abce83171b02c1d618af23a4188b5e2e43f9c2bee001dd2fa11f8e85f3f22756d808a3da50c615c8a501b2968b564fb292dd5a5321809dd0a6edb2cef78750219a849780b4eaff1870b62fdbb80d84ef5ac4bacedd72a813d9a59f13292b5f6ec28ca02ebdb8c8aab5480b4583f0e1417d51076de78ac97eefcd1a0a39b5d711)⟩⟩ Kq
end Aster71.Contact.Extra19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Extra19
open Swell MarkMove18 Disc18 Broad19.Tall
theorem nlD1:Vault19.Window 3 27 16 102905000000000000 0 4338586 4379099 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨818518,334955,1100889,693603,3695,0,⟨21620451990178145920915,155237228812544264688,0⟩⟩,⟨47061278964516669052306738,1218420710,(Aster71.Swell.naa6 29 31900 205341571 7160211 15950 3453714 47852 1202939799964 0xd8f8189ceec63c2d223f891df7614a17264c6df2f6646de6adf4212b5463f0ab722bd45680e841aeaac5175b801cff45873c798d9ce5da7d84d45ac895709022fdd9ffe23f2784b3f3cabb13f1147dc7e5452a1de0803217ad71521e735ec1f81e4e3c7bf279940cc5e3e9ba122c54f5a2e90854c6ac8b217d22819ee2609a000831098aa79910840bc1b7bf6e766b4cbbe)⟩⟩ Kq
theorem nlD2:Vault19.Window 3 27 16 102905000000000000 0 4379100 4419614 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨818518,336734,1106768,696247,3767,0,⟨22019699614191961968254,152934106278198306316,0⟩⟩,⟨47551889427712347524440820,1219851730,(Aster71.Swell.naa6 31 32069 205829906 7142387 16034 3458381 42762 766896402006 0xecca2fef7fa7546dca1913687e88618642aaa80bee8b725dc724f90badc052c5a8d1fb0805492a91e939a54f5c6e5c6239ceb468a7ee29cc2ea0f118efa48f4d79e5b79a5dd09d6bd3cb7fd66f8033e9a036039e26a276b36037d3ef7776bb755adbfebfa9fd3f8a4aa6a2e14edb867cc465d95ba4ea4b54ac1e70eaf500c1459be7f0295f48bdc706fb19ba00ce2c250d6bf93e4889d4d989)⟩⟩ Kq
theorem nlD3:Vault19.Window 3 27 16 102905000000000000 0 4419615 4460129 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨818518,338513,1106768,699125,3847,0,⟨22443935753959444369867,149869540586220994238,0⟩⟩,⟨47877287019196479759444549,1220831203,(Aster71.Swell.naa6 35 31735 205616453 6298192 14105 0 42315 603519591675 0x3464f03c6c451fa34d7dab2a0ca812d065fb1f3629f877e4757d271cb45fab0501fe4363770c522ae5da562914540cedcd8bdae1b771c58c4f24d2e6b6aba9891da1a844a87ae508664e1675fc89dbda4adb43b4c70365c9923a9a1ecf54aab6cd385c4d7152dbbea22ad4237c264753c85f202bbb47c8056088cb53399e49ac15352105c03dcdceacdbb7d6eafb333e176176b5c588f7f07e2b1a386fdbb02b2caf5635858661c9e7f2b4c)⟩⟩ Kq
theorem nlD4:Vault19.Window 3 27 16 102905000000000000 0 4460130 4500644 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨818518,339438,1106768,701300,3898,0,⟨22871127724069233061014,141611801400627344275,0⟩⟩,⟨48177381694261918337031748,1220719744,(Aster71.Swell.naa6 33 32327 205624087 7100926 16163 2145732 43105 717005983700 0xc837205bc2d5a1aa43b9b2800994a7ede7a1dac87f9179219d3ba2185b35d6a0ef0d8c2b0be2a56df09806d907b445b7d30ce75a7e79eb0c3d127e6ff115d013a1ac0566321580cfb49e975ea685855d097e17dfcef0062011431f88e14a7a7593fa945e2401234ee6360a2fb108cf8e7ae7f1250413bbcece8a0abba558602d01da124b4e0b9dbbfe469aa24c71e52f5644a367b004dc9658a9865c78d21cbf465ec)⟩⟩ Kq
theorem nlB8:Vault19.Window 3 27 16 102905000000000000 0 4500645 4541158 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨818518,341241,1106768,704991,4007,0,⟨23383029955237508264727,135706451837868383784,0⟩⟩,⟨48726894580004089029663704,1220095911,(Aster71.Swell.naa6 30 37915 206560431 7939519 16249 3597723 43334 783467713164 0x284b3681814dc5d725e8ebc1f13b80757171744a43b6aae62745f0a8a773eed1d120715d2211fcc75d92e0c378612b348f1f825ec1e5bb5039bb161f86ee27f3a3d8783aba9f8e71c350fab715351b6982edd950d9811fed92f0cfc3ac425a2e3c63f05c1f9947f35506b813cd452aebebb64070f3e365818631aa5c51c54d8636631585a423cc2bf2fdfa94f48717e2a3c469750)⟩⟩ Kq
end Aster71.Contact.Extra19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Extra19
open Swell MarkMove18 Disc18 Broad19.Tall
theorem nlB9:Vault19.Window 3 27 16 102905000000000000 0 4541159 4581673 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨848392,355585,1145403,734757,4273,0,⟨27610819721320886786757,149005001886065423655,0⟩⟩,⟨56829025074739650927126805,1264036770,(Aster71.Swell.naa6 28 39509 213923659 8153265 22576 0 45156 677641687236 0x15d56f7635ac380e1e241e3fc2dbce7592ba88aaab553c6ef81c0de78e10523a8596c2ea028ce89b240c13100c9c7ff66cab295f2bd2932c591add434f3d8a9032c5d5e9b748c518d5d04fc4fb23fc8ec178c783269b4781bfa8ec2b3fdadece2a0d531652df856d21f01f82609e1baa46e1f41e5367d1f03fc3590a3428f82ed585f8177cad5f554c91)⟩⟩ Kq
theorem nlC0:Vault19.Window 3 27 16 102905000000000000 0 4581674 4622188 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨846126,355585,1139319,735873,4342,0,⟨27728446502399787641236,141805755655184395043,0⟩⟩,⟨56393826502386125418074932,1259232318,(Aster71.Swell.naa6 28 39509 213076893 8065031 22576 0 45156 675114892944 0x13aa4f7cb35dc22b53841514f6c8ded53ec435b9cd0c8f5b1bf41e644cf613476962437a3f68c683239ef0722222ab3c0a832a6ba8b475c5d110d146ec021bc5fdffdb80c69fb9ca85bf986e4afe7c853cd67e2a2e96d57451eca2d927a33a21840ee379832440ff34444e08533c6f0526022f8ef0bc1d1c6d70466868209eb24c0342ab026a20af179d)⟩⟩ Kq
theorem nlC1:Vault19.Window 3 27 16 102905000000000000 0 4622189 4662703 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨834950,352752,1124070,730601,4416,0,⟨27128750532388929796668,118320738388155341236,0⟩⟩,⟨54150463671040265943551870,1241949155,(Aster71.Swell.naa6 25 39194 210471355 9957373 22397 1015532 50394 1165748376708 0x45101a2281172152ff17bd2de665ce8716f8f8a85395480ff6bd01b1f554fe55a0260af132370046a022ef59d3b2b166470d7746c18941b46504b3565844611b0e0a60782eaa64fe13520f01cd714de9f60a545e004955b158a1cd0bdfc4726031e0a24cd2d6e6789f65c586a4a09b3cb8da990717dcbfce358dafc817b)⟩⟩ Kq
theorem nlC2:Vault19.Window 3 27 16 102905000000000000 0 4662704 4703217 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨837186,355585,1130072,737375,4571,0,⟨28125393872735484855061,109200743019994578737,0⟩⟩,⟨55621562179744684408925477,1244531970,(Aster71.Swell.naa6 21 50797 214261754 11944801 28221 0 50799 1126084292550 0x1a6b344a5bd154fa1db3401a432f345efde96751703f443ebbfcf28bace26a89889ff4d3659e04006b11e6b9f85d1698ff56454603bc0093014ac7a808bde1eb825367fda1ff4b469ff35025c13b39e2826f5fe9f45a729723bd1f886253482a3b696427705c86d0ca5)⟩⟩ Kq
theorem nlC3:Vault19.Window 3 27 16 102905000000000000 0 4703218 4743732 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨803439,341680,1077140,712352,4524,0,⟨24308993315967244096232,81623193394724846256,0⟩⟩,⟨47213228775128047039231191,1188726860,(Aster71.Swell.naa6 19 52566 206053236 13172005 26283 3547676 52567 1385235280868 0x5090d72e6b2bd67317510a94fd1ff71f91603cca550ad712669961ddf90d7fa07d2595d81f94aa5ae676fa587ef1bb4cdeae1ad37f4e888fd56055d027588ca44a6aef6b457c688015b3ff5c1d29ee120ad7b7cdef7ca52661c985585c93c341)⟩⟩ Kq
theorem nlC4:Vault19.Window 3 27 16 102905000000000000 0 4743733 4784246 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨814193,348092,1091753,726919,4732,0,⟨26315080464460434920323,75657712366297360064,0⟩⟩,⟨50515483437701734490455950,1204476627,(Aster71.Swell.naa6 17 53552 209212551 17736206 35701 0 44629 1031315762334 0x5632e26d396a6d73169804a2cbcc5fd46d1f916379b434a477a115555ede7a7175c67bb0b72ece83859ab0126fc81c0cf695fbefb48e8f3cb6bcc4eecef3a2901e083ecea3a9c194eee3b634cf28e0d57ef9523dde)⟩⟩ Kq
theorem nlC5:Vault19.Window 3 27 16 102905000000000000 0 4784247 4824761 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨796895,341680,1063756,717005,4795,0,⟨24925087617762100385029,49910018101015620181,0⟩⟩,⟨46561717791290843185858320,1175172817,(Aster71.Swell.naa6 16 52566 204530428 17461457 35044 0 52567 1185380908702 0x354a5cbbdbfa70576b9a20f9da2827174df509aa26523b0b51d67f2be547f36d3ec460475ab4b7c79f9842d6a1313ffaad57aeb4356675d8978a456eeddaa97db22398a381fdac0ad1e2303fc34f4ea31)⟩⟩ Kq
end Aster71.Contact.Extra19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
namespace Aster71.Contact.Extra19
open Swell MarkMove18 Disc18 Broad19.Tall
theorem nlC6:Vault19.Window 3 27 16 102905000000000000 0 4824762 4865275 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 Vault19.buy naN6 ⟨⟨792685,341680,1054928,722355,5062,0,⟨25409459878578650583862,25792544462406866099,0⟩⟩,⟨46365242610234140227295293,1163833570,[(63274,206910585),(113893,230604898),(151857,255481577),(189822,285739147),(227786,319737792),(265750,356151870),(316370,407026576),(354334,454298617),(404953,518772619),(455573,583259704),(518847,663878403),(582121,744505557),(658049,841264736),(759288,970287814)]⟩⟩ Kq
theorem nAx1:Vault19.Window 3 27 16 102905000000000000 0 3563865 4865275 0 0 ⟨10000,62656461058,15195,60890702248,0,0⟩:=
 (Vault19.Window.joinL nlB7 (Vault19.Window.joinL nlC7 (Vault19.Window.joinL nlC8 (Vault19.Window.joinL nlC9 (Vault19.Window.joinL nlD0 (Vault19.Window.joinL nlD1 (Vault19.Window.joinL nlD2 (Vault19.Window.joinL nlD3 (Vault19.Window.joinL nlD4 (Vault19.Window.joinL nlB8 (Vault19.Window.joinL nlB9 (Vault19.Window.joinL nlC0 (Vault19.Window.joinL nlC1 (Vault19.Window.joinL nlC2 (Vault19.Window.joinL nlC3 (Vault19.Window.joinL nlC4 (Vault19.Window.joinL nlC5 nlC6)))))))))))))))))
theorem nq9T:Broad19.Tall.Tariff.Valid 27 6 ⟨21,3112,2712,783,498,704,0,15195,2101009592⟩:=
 ⟨nq7x,by decide,by decide,by decide⟩
theorem nB8p:Track19 3 27 16 102905000000000000 3563865 4865275 ⟨21,3112,2712,783,498,704,0,15195,2101009592⟩:=
 beginAll (n:=8) nq9T Kq nAx1
theorem nm26:Slide19.Info 2 1 16 27 16 102905000000000000 100568199064 ⟨16,52,27,1,2,88302⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨100568199064,88302,260,4389673,442800⟩) Kq
theorem nlD5:Vault19.Window 3 27 16 102905000000000000 1 3563865 4865275 132178 166428 ⟨10000,65328652398,15885,61097612187,2101009592,15195⟩:=
 Vault19.buy nm26 ⟨⟨705026,301620,1469288,786074,4979,28,⟨24605373887733510609968,9681976569643071256,9237600672650080126345⟩⟩,⟨50195828149013133919229676,1011866358,[(402160,510302963)]⟩⟩ Kq
theorem nAx2:Vault19.Window 3 27 16 102905000000000000 1 3563865 4865275 132178 166428 ⟨10000,65328652398,15885,61097612187,2101009592,15195⟩:=
 nlD5
theorem nq9U:Broad19.Tall.Tariff.Valid 27 6 ⟨21,2263,3733,487,393,879,0,15885,2160427247⟩:=
 ⟨nq7y,by decide,by decide,by decide⟩
theorem nB8q:Track19 3 27 16 102905000000000000 3563865 4865275 ⟨21,2263,3733,487,393,879,0,15885,2160427247⟩:=
 nB8p.next (m:=166428) (n:=6) Kq nq9U Kq nAx2
theorem noz3:Vault19.Low 3 27 16 102905000000000000 3563865 4865275:=
 nB8q.done (by decide) Kq
theorem ns8f:Vault19.Item 3 27 16 102905 4865275:=
 Vault19.conclude (by decide) (by decide) (by decide) noz3
theorem nl8u:SlideBounds19.ResidualFrom 3 27 16 102905 4865275:=
 ns8f.discharge (by decide)
end Aster71.Contact.Extra19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq7A:Hexa18.Net 132178 14 3016 3856 1489 0 50 0 15396 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:10+1≤ i
 · exact Hexa18.Shift19.pitch (t:=10) (by decide+kernel) hi hz
 have hl:i≤10:=by omega
 interval_cases i
 · exact⟨4605,0,10790,1,by decide+kernel⟩
 · exact⟨1539,1928,16922,1,by decide+kernel⟩
 · exact⟨4617,3844,62334,3,by decide+kernel⟩
 · exact⟨4617,778,73866,3,by decide+kernel⟩
 · exact⟨1539,1,26162,1,by decide+kernel⟩
 · exact⟨1250,0,31079,1,by decide+kernel⟩
 · exact⟨1079,0,35354,1,by decide+kernel⟩
 · exact⟨3849,0,156936,4,by decide+kernel⟩
 · exact⟨2500,0,133172,3,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem na6R:Slide19.Info 2 1 11 18 11 88370000000000000 87928413507 ⟨11,34,17,1,2,88248⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨87928413507,88248,180,3039005,278800⟩) Kq
theorem nla7:Vault19.Window 3 18 11 88370000000000000 0 2375910 3098781 0 0 ⟨10000,44534652816,15396,43036200000,0,0⟩:=
 Vault19.buy na6R ⟨⟨504525,209459,1810744,401401,1728,0,⟨1835812622054371048917,45603610932344610505,0⟩⟩,⟨4061499717425883907379498,466248519,(Aster71.Swell.naa6 16 25846 121706513 7575570 14769 285885 18464 155550780416 0x73f667f805811e58a9966267581022e70eacfd014e2d893407b84d02ef0c9a050df8e431fc6cd667bdb429f7b24e9d77c34bba0871aa5f11d50ee34e152b9f5e2240fb061a03167b46a0d)⟩⟩ Kq
theorem nla8:Vault19.Window 3 18 11 88370000000000000 0 3098782 3278676 0 0 ⟨10000,44534652816,15396,43036200000,0,0⟩:=
 Vault19.buy na6R ⟨⟨504525,213626,1055756,407024,1936,0,⟨1968529993328171357075,45699518101693797485,0⟩⟩,⟨3507129523236685485191685,464486272,(Aster71.Swell.naa6 66 10306 86533262 1223264 4122 318143 10308 28473726552 0x113d30deda2348cfa23161952dd4a558059b37f3986eea4220cf7e5b1c9aeb64c6035adb3c3718bb3d4af67b13141704710868bd3303b82b4c3afc9678cb53b1daf3a0c8b9add4aa1d16d9801edc1b97aaef1f92e59a7fb81bc130ad0234939fb8f39cd43eb4fc7e33c5b28c3421c7b1ed6795446deb210f01c54775dc27f9c2ec521783c361f52f2342855ee27d54dfbe637014500b8da53050e7aaa3446fcaff58026ec883836b880b2b13979ea15eea08cd120774d1a09232cbea37e7b8411ef2ea78d64e6d7ea90d8e1bde9cfee5f0c439e978c634039f00741f624136231adbdf452dad16c0bebddf38d4053277aba5e3ea4d1c90a028926a457ccbe15a8e562ae37c726f2a4311cdad32551cb5a55912cd7b3188b130d913819d10c9)⟩⟩ Kq
theorem nla9:Vault19.Window 3 18 11 88370000000000000 0 3278677 3368623 0 0 ⟨10000,44534652816,15396,43036200000,0,0⟩:=
 Vault19.buy na6R ⟨⟨504525,216524,1091367,466594,4995,0,⟨2935969755751025775521,21245352459991701,0⟩⟩,⟨3568858821341054746139932,450926098,(Aster71.Swell.naa6 58 10446 88329305 1463607 4178 701429 11493 37522507302 0x294d6f7f73d05bed9ad9afe098890ec31d06f0ff3acd43d9a6c7c3a094823461f5347fd099b9dd6c2a714e52c63d6381e832d324847e696ad9856f81a8ab22ba9a17b02b872bba8acabba50b88800f7ace3c9b8443e3bb5d1fc38e98175eebee6650777be0532b33aed897018791515aa31145ff827bbd13535ce9f9ec977f5a80dd3026258116d1221fb987b751edfc7bbcf4f30151bd0afeb34b5feef2cd08888f6b400ccafd02c512ed611ee48207f4807de60e073f105ae80d0dc647ecd42ef9e74074a844cd7c8cd9cf73cf243d9c917f92b08bcf5a55719255dd5cf558f32b497dc379b66e2fe188735cc1509c81d86c3b55586d12592266fe2d4dd0)⟩⟩ Kq
theorem nlb0:Vault19.Window 3 18 11 88370000000000000 0 3368624 3458570 0 0 ⟨10000,44534652816,15396,43036200000,0,0⟩:=
 Vault19.buy na6R ⟨⟨504525,219422,1091367,467837,4930,0,⟨3052029437690130000572,185474420751554886,0⟩⟩,⟨3796577970823344377149960,457221810,(Aster71.Swell.naa6 19 23208 91279481 5863272 11604 2233331 19341 127009484532 0x1c93995f870065afa96769490678d1dffefacd2c84e72522706c72789a5c4644579116288c4d4420ee86f40690ab8057ddc997929a1419a0ef17cc23771e211e159f104edb512a6b416821981e4d066c79047223edc45ffb)⟩⟩ Kq
theorem nlb1:Vault19.Window 3 18 11 88370000000000000 0 3458571 3548517 0 0 ⟨10000,44534652816,15396,43036200000,0,0⟩:=
 Vault19.buy na6R ⟨⟨504525,223827,1069887,471333,4980,0,⟨3209180082111869298086,711332722144287353,0⟩⟩,⟨4117058418859751479226816,466426970,(Aster71.Swell.naa6 10 34195 94840409 15914484 22797 0 22798 159991895592 0x111ef9e247199483c17786c9786af7e45289c5c6ea88a737f8b294468b835e862941afe7c1489ba2d9414ae4e61af4)⟩⟩ Kq
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq7L:Hexa18.Net 132178 17 3160 2297 658 491 912 0 14849 2081503974:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:14+1≤ i
 · exact Hexa18.Shift19.pitch (t:=14) (by decide+kernel) hi hz
 have hl:i≤14:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1570,1394,16860,1,by decide+kernel⟩
 · exact⟨16926,7432,168444,9,by decide+kernel⟩
 · exact⟨5000,0,68074,3,by decide+kernel⟩
 · exact⟨4358,0,76772,3,by decide+kernel⟩
 · exact⟨14849,0,352207,12,by decide+kernel⟩
 · exact⟨1000,0,35286,1,by decide+kernel⟩
 · exact⟨4358,0,199102,5,by decide+kernel⟩
 · exact⟨14849,0,753011,18,by decide+kernel⟩
 · exact⟨5000,0,333892,7,by decide+kernel⟩
 · exact⟨14849,0,1107349,22,by decide+kernel⟩
 · exact⟨14849,0,1301526,24,by decide+kernel⟩
 · exact⟨5000,0,539226,9,by decide+kernel⟩
theorem nq7M:Hexa18.Net 132178 17 3144 3733 1365 393 0 0 15885 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:13+1≤ i
 · exact Hexa18.Shift19.pitch (t:=13) (by decide+kernel) hi hz
 have hl:i≤13:=by omega
 interval_cases i
 · exact⟨4509,0,10982,1,by decide+kernel⟩
 · exact⟨1365,2063,17270,1,by decide+kernel⟩
 · exact⟨4509,3988,62946,3,by decide+kernel⟩
 · exact⟨4095,1396,77808,3,by decide+kernel⟩
 · exact⟨30594,7255,603080,22,by decide+kernel⟩
 · exact⟨1250,0,31097,1,by decide+kernel⟩
 · exact⟨5491,0,174460,5,by decide+kernel⟩
 · exact⟨15885,0,610008,16,by decide+kernel⟩
 · exact⟨2500,0,133514,3,by decide+kernel⟩
 · exact⟨5491,0,329334,7,by decide+kernel⟩
 · exact⟨5000,0,358303,7,by decide+kernel⟩
 · exact⟨625,0,57704,1,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem ncn8:Slide19.Info 2 1 11 21 11 90493000000000000 89949826185 ⟨11,40,17,1,2,88293⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨89949826185,88293,247,4171183,278800⟩) Kq
theorem nli4:Vault19.Window 4 21 11 90493000000000000 0 2771895 3376496 0 0 ⟨10000,45786627770,14849,45871327558,0,0⟩:=
 Vault19.buy ncn8 ⟨⟨720000,293983,1299052,571887,2149,0,⟨7347316593062530311907,194746946952090998586,0⟩⟩,⟨14233016881662585983600522,660217146,(Aster71.Swell.naa6 13 37428 128617389 15993128 22457 0 29944 296804838168 0xa0780df2a8f88865f80dd28cd372da73aa62d89cb3ef83f3a2f4a9c8e990fa187870eeaa6a7bf582101f16dc3e3c9672a4c992d0dfcb0a67eeb5f3cb863e)⟩⟩ Kq
theorem nli5:Vault19.Window 4 21 11 90493000000000000 0 3376497 3676875 0 0 ⟨10000,45786627770,14849,45871327558,0,0⟩:=
 Vault19.buy ncn8 ⟨⟨720000,310809,1233906,570414,1905,0,⟨8006671792396519371425,236501048279127846487,0⟩⟩,⟨16212252578209863384071390,711722339,(Aster71.Swell.naa6 26 23742 126352840 6019354 13567 40138 27135 345636078480 0x181e30e7580cfc1c8e0813a0e8972461edcb1db36853897ec3e907d11217bbe1f73514db1cf66e9104924281af4d569016c8a7b3d0923bca63239d42f0eb4281212460570014a761769c622e9f713d65f5461cb683e8975b4b831a9189e64f9f00ccecc04699a66a6f3ecd5fc5c57324f56f29d3050a0268e27ef9f0d6)⟩⟩ Kq
theorem nli6:Vault19.Window 4 21 11 90493000000000000 0 3676876 3977254 0 0 ⟨10000,45786627770,14849,45871327558,0,0⟩:=
 Vault19.buy ncn8 ⟨⟨720000,325853,1137241,570218,1754,0,⟨8621154408578447961498,277173164783423890486,0⟩⟩,⟨18963227488905606634749829,758790876,(Aster71.Swell.naa6 12 41485 131979435 20624787 33188 0 33191 699014110041 0x11db3b7f8e15b1f1ddab728d585afd2f38aaf3cb430186c2222d2cb92d36c7a35762d6ca84496f499488e5de0521b14cc9b59c377f4d5d17d10edaa)⟩⟩ Kq
theorem nAl9:Vault19.Window 4 21 11 90493000000000000 0 2771895 3977254 0 0 ⟨10000,45786627770,14849,45871327558,0,0⟩:=
 (Vault19.Window.joinL nli4 (Vault19.Window.joinL nli5 nli6))
theorem nq8V:Broad19.Jet.Tariff.Valid 21 4 ⟨17,3160,2297,658,491,912,0,14849,2081503974⟩:=
 ⟨nq7L,by decide,by decide,by decide⟩
theorem nB7r:Track19 4 21 11 90493000000000000 2771895 3977254 ⟨17,3160,2297,658,491,912,0,14849,2081503974⟩:=
 beginAll (n:=4) nq8V Kq nAl9
theorem nm1Q:Slide19.Info 2 1 11 21 11 90493000000000000 89949826185 ⟨11,40,17,1,2,88293⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨89949826185,88293,247,4171183,278800⟩) Kq
theorem nli7:Vault19.Window 4 21 11 90493000000000000 1 2771895 3977254 132178 168539 ⟨10000,50311178098,15885,47672960000,2081503974,14849⟩:=
 Vault19.buy nm1Q ⟨⟨487155,216285,1936602,541043,4493,19,⟨4179400224320636695606,8999302550615911594,1442029906429856082796⟩⟩,⟨5324894210872912759035519,461499002,[(132174,190332493),(264348,319329536)]⟩⟩ Kq
theorem nAm0:Vault19.Window 4 21 11 90493000000000000 1 2771895 3977254 132178 168539 ⟨10000,50311178098,15885,47672960000,2081503974,14849⟩:=
 nli7
theorem nq8W:Broad19.Jet.Tariff.Valid 21 4 ⟨17,3144,3733,1365,393,0,0,15885,2160360000⟩:=
 ⟨nq7M,by decide,by decide,by decide⟩
theorem nB7s:Track19 4 21 11 90493000000000000 2771895 3977254 ⟨17,3144,3733,1365,393,0,0,15885,2160360000⟩:=
 nB7r.next (m:=168539) (n:=5) Kq nq8W Kq nAm0
theorem now0:Vault19.Low 4 21 11 90493000000000000 2771895 3977254:=
 nB7s.done (by decide) Kq
theorem ns7k:Vault19.Item 4 21 11 90493 3977254:=
 Vault19.conclude (by decide) (by decide) (by decide) now0
theorem nl7x:SlideBounds19.ResidualFrom 3 21 11 90493 3977254:=
 ns7k.discharge (by decide)
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq7R:Hexa18.Net 132178 17 2595 3632 452 0 922 103 15315 2131027318:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:15+1≤ i
 · exact Hexa18.Shift19.pitch (t:=15) (by decide+kernel) hi hz
 have hl:i≤15:=by omega
 interval_cases i
 · exact⟨4891,0,10218,1,by decide+kernel⟩
 · exact⟨2748,3735,34504,2,by decide+kernel⟩
 · exact⟨14673,10436,181962,9,by decide+kernel⟩
 · exact⟨1594,109,23951,1,by decide+kernel⟩
 · exact⟨30606,5145,594520,22,by decide+kernel⟩
 · exact⟨1250,0,30342,1,by decide+kernel⟩
 · exact⟨5109,0,180235,5,by decide+kernel⟩
 · exact⟨15315,0,614616,16,by decide+kernel⟩
 · exact⟨2500,0,130369,3,by decide+kernel⟩
 · exact⟨5109,0,342584,7,by decide+kernel⟩
 · exact⟨15315,0,1126794,22,by decide+kernel⟩
 · exact⟨625,0,56482,1,by decide+kernel⟩
 · exact⟨1703,0,184926,3,by decide+kernel⟩
 · exact⟨15315,0,1787693,28,by decide+kernel⟩
theorem nq7S:Hexa18.Net 132178 17 2258 4045 413 0 920 111 15712 2160366688:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:16+1≤ i
 · exact Hexa18.Shift19.pitch (t:=16) (by decide+kernel) hi hz
 have hl:i≤16:=by omega
 interval_cases i
 · exact⟨4511,0,10978,1,by decide+kernel⟩
 · exact⟨1333,2078,17334,1,by decide+kernel⟩
 · exact⟨13533,11956,188802,9,by decide+kernel⟩
 · exact⟨4022,1467,78313,3,by decide+kernel⟩
 · exact⟨14957,3877,305938,11,by decide+kernel⟩
 · exact⟨1250,0,31061,1,by decide+kernel⟩
 · exact⟨5489,0,174330,5,by decide+kernel⟩
 · exact⟨982,0,38520,1,by decide+kernel⟩
 · exact⟨2500,0,133660,3,by decide+kernel⟩
 · exact⟨5489,0,330123,7,by decide+kernel⟩
 · exact⟨7856,0,564955,11,by decide+kernel⟩
 · exact⟨625,0,57959,1,by decide+kernel⟩
 · exact⟨7856,0,778330,13,by decide+kernel⟩
 · exact⟨5000,0,582282,9,by decide+kernel⟩
 · exact⟨500,0,71198,1,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem na58:Slide19.Info 2 1 13 22 13 95674000000000000 94713492768 ⟨13,42,21,1,2,88275⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨94713492768,88275,220,3714339,344400⟩) Kq
theorem nlk0:Vault19.Window 3 22 13 95674000000000000 0 2903890 3607525 0 0 ⟨10000,51887086308,15315,50315489770,0,0⟩:=
 Vault19.buy na58 ⟨⟨729637,299301,1137241,600603,3105,0,⟨10229438444097144567556,147445268603582327592,0⟩⟩,⟨19559534871952937255889164,799063557,(Aster71.Swell.naa6 20 37412 144234285 9733876 18706 1021997 31178 271186150466 0xc35379df06139624ae5ed9029d2be89e0ca6e6f4b39626c88ea1cda68d92d163b049ed48d69d0a6d52a25559063e8530aac829849681eda2a68d3f4084d1dcc4d6e6a183269884b9adfc15395b15acc898cd24da771442b639edbc65245e5e)⟩⟩ Kq
theorem nlk1:Vault19.Window 3 22 13 95674000000000000 0 3607526 3694977 0 0 ⟨10000,51887086308,15315,50315489770,0,0⟩:=
 Vault19.buy na58 ⟨⟨729637,303307,1164851,608173,3419,0,⟨10892664193736157782093,135090038585732501950,0⟩⟩,⟨20199104803593167291694520,801719467,(Aster71.Swell.naa6 21 31594 144888246 8527030 18956 492044 31596 258935096856 0x123e9f6e2e939b862bc5a7978e7fb6c8d35ae150511f8c40ac0efa1f374ed03e783d67e1a7127431b2ee661d6cdccb9ab786b635d72f406c83a3df2c2a2d966f388e23d8205c59b128413c74178fb4714702f3b25ddacad6521bd361f6b342289dc64008)⟩⟩ Kq
theorem nlk2:Vault19.Window 3 22 13 95674000000000000 0 3694978 3782428 0 0 ⟨10000,51887086308,15315,50315489770,0,0⟩:=
 Vault19.buy na58 ⟨⟨729637,303307,1190325,621769,3974,0,⟨11564714134479471228593,107802679532165849031,0⟩⟩,⟨19674204196478310002558978,789984165,(Aster71.Swell.naa6 52 20536 144286854 2563712 7701 1451478 20538 156479371146 0x3534000ff823df18987d8a80c03e39557677bd6643dd1276f3f430db06766de26f77c788d5688ee258e9b870c9ec43477557f478d8e3cf2559c9d4b06a3c80ec791e1d3000a7b424a990d6d52da8b97c23a7b636f4ba6f864b61a493d93cd518d5665f220314faf9826b8e1c03ebf2456464dae23503a791964b700370fb50381458fe5b66841877c6f3b73ab41742d8ee35f78bcc27c8bde39ae8cbf181601788ee6bc89f6e92c9f8accaa2d02a3bbe886eec5bef9f5f8b3e368937ed609b620016ff6542e8f6ebbb72190f0865ea2fe39cf7244a30778404ffef0f5dae6c6ddad840ac900df709c0bf065587bff6b1c42a)⟩⟩ Kq
theorem nlk3:Vault19.Window 3 22 13 95674000000000000 0 3782429 3869879 0 0 ⟨10000,51887086308,15315,50315489770,0,0⟩:=
 Vault19.buy na58 ⟨⟨729637,309749,1206259,668551,6015,0,⟨14545736478977613683088,3980256960560479088,0⟩⟩,⟨20778993403687106819110927,783862518,(Aster71.Swell.naa6 31 23968 146702709 5032852 11984 2636080 27965 334550244805 0x6e625cd5a05b748c55f2b498af01f78f63017f317954a6c267e66eef6e00c4ef2469d91f717c380a10b63a89f3be457fd60d6b0b286ddd3eaba420b076b84223b23b100d0617f6a08bac73436b4ee18e97ec7eb632e5964e334d6cc0abb780aad2c6cbf767d3bc57f29f2760741c7a290b57df4dd0d318b23645cffa55a09dce1d4f8511f93e0b9af5a2cb18d0d673f3ba68201d6)⟩⟩ Kq
theorem nlk4:Vault19.Window 3 22 13 95674000000000000 0 3869880 3957330 0 0 ⟨10000,51887086308,15315,50315489770,0,0⟩:=
 Vault19.buy na58 ⟨⟨729637,313895,1189894,673321,6096,0,⟨15194547216497648978040,0,0⟩⟩,⟨21657481578152470024178770,794114661,(Aster71.Swell.naa6 22 32385 148030397 8081547 20241 0 32387 458997178942 0x135636dcec154323c714ff6981ee839244e5b2a1fce8ced95d2c7b28f9433e0bd70e5d942bf84bb4c1f07bfcdc72d0a4c3c55f2e0858154b3d8e258485e623c367e41338bf950dcb031abb28f38dafff6aa64b1068ea7c0ed29a0edbde9e3f09e1c81717339a8fe6a629d5)⟩⟩ Kq
theorem nlk5:Vault19.Window 3 22 13 95674000000000000 0 3957331 4044781 0 0 ⟨10000,51887086308,15315,50315489770,0,0⟩:=
 Vault19.buy na58 ⟨⟨729637,315911,1180966,675623,6066,0,⟨15538075891211423680757,897074758493187789,0⟩⟩,⟨22708858057057061620095674,799613089,(Aster71.Swell.naa6 11 47532 152306928 18314500 38026 0 38028 532298907456 0x11cbe8a7d75e3a6953d0e4a62a9822ec0cc65490ee866226282a882b78ce6f1b630788fbe92bc0d5702c01d3b067373a76cbdae47801)⟩⟩ Kq
theorem nlk6:Vault19.Window 3 22 13 95674000000000000 0 4044782 4132232 0 0 ⟨10000,51887086308,15315,50315489770,0,0⟩:=
 Vault19.buy na58 ⟨⟨714463,315911,1164945,665568,5986,0,⟨15088164466269992310746,0,0⟩⟩,⟨22422539219809160891734191,799856207,(Aster71.Swell.naa6 9 57039 154600320 23779261 42779 0 42781 935479977196 0x2d8df72da80c72561aaa8d5dd9604686c9ac830276cafda94bc51ff8fed94e0caab087fea4c2bf9b32a02cda80)⟩⟩ Kq
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nlk7:Vault19.Window 3 22 13 95674000000000000 0 4132233 4219683 0 0 ⟨10000,51887086308,15315,50315489770,0,0⟩:=
 Vault19.buy na58 ⟨⟨719871,324483,1110197,674012,6050,0,⟨16313471189630296703530,1284736658156048334,0⟩⟩,⟨24823679841596930714624594,821958337,[(73233,160549714),(131821,200363200),(190408,251101368),(263642,322290555),(336876,398780952),(424756,496772362),(541931,633690280)]⟩⟩ Kq
theorem nlk8:Vault19.Window 3 22 13 95674000000000000 0 4219684 4307134 0 0 ⟨10000,51887086308,15315,50315489770,0,0⟩:=
 Vault19.buy na58 ⟨⟨710236,324483,1110197,669897,6050,0,⟨16092062078455009843871,0,0⟩⟩,⟨24928539147422777285186817,821726485,[(87880,168744004),(153791,218276840),(219701,278573304),(307582,367680381),(395463,462413264),(527284,616400544)]⟩⟩ Kq
theorem nAn3:Vault19.Window 3 22 13 95674000000000000 0 2903890 4307134 0 0 ⟨10000,51887086308,15315,50315489770,0,0⟩:=
 (Vault19.Window.joinL nlk0 (Vault19.Window.joinL nlk1 (Vault19.Window.joinL nlk2 (Vault19.Window.joinL nlk3 (Vault19.Window.joinL nlk4 (Vault19.Window.joinL nlk5 (Vault19.Window.joinL nlk6 (Vault19.Window.joinL nlk7 nlk8))))))))
theorem nq81:Broad19.Jet.Tariff.Valid 22 5 ⟨17,2595,3632,452,0,922,103,15315,2131027318⟩:=
 ⟨nq7R,by decide,by decide,by decide⟩
theorem nB7x:Track19 3 22 13 95674000000000000 2903890 4307134 ⟨17,2595,3632,452,0,922,103,15315,2131027318⟩:=
 beginAll (n:=7) nq81 Kq nAn3
theorem nm11:Slide19.Info 2 1 13 22 13 95674000000000000 94713492768 ⟨13,42,21,1,2,88275⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨94713492768,88275,220,3714339,344400⟩) Kq
theorem nlk9:Vault19.Window 3 22 13 95674000000000000 1 2903890 4307134 132178 164199 ⟨10000,53532524672,15712,50755580320,2131027318,15315⟩:=
 Vault19.buy nm11 ⟨⟨511000,219180,1936602,588126,3941,32,⟨6053120180349876823463,11070381718025343353,2698010005320450361802⟩⟩,⟨9484809718117296771791064,562450486,[(237445,309702404)]⟩⟩ Kq
theorem nAn4:Vault19.Window 3 22 13 95674000000000000 1 2903890 4307134 132178 164199 ⟨10000,53532524672,15712,50755580320,2131027318,15315⟩:=
 nlk9
theorem nq82:Broad19.Jet.Tariff.Valid 22 5 ⟨17,2258,4045,413,0,920,111,15712,2160366688⟩:=
 ⟨nq7S,by decide,by decide,by decide⟩
theorem nB7y:Track19 3 22 13 95674000000000000 2903890 4307134 ⟨17,2258,4045,413,0,920,111,15712,2160366688⟩:=
 nB7x.next (m:=164199) (n:=7) Kq nq82 Kq nAn4
theorem now4:Vault19.Low 3 22 13 95674000000000000 2903890 4307134:=
 nB7y.done (by decide) Kq
theorem ns7u:Vault19.Item 3 22 13 95674 4307134:=
 Vault19.conclude (by decide) (by decide) (by decide) now4
theorem nl7I:SlideBounds19.ResidualFrom 3 22 13 95674 4307134:=
 ns7u.discharge (by decide)
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq7T:Hexa18.Net 132178 17 3093 4195 1161 0 130 0 15486 2160401910:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:11+1≤ i
 · exact Hexa18.Shift19.pitch (t:=11) (by decide+kernel) hi hz
 have hl:i≤11:=by omega
 interval_cases i
 · exact⟨4514,0,10972,1,by decide+kernel⟩
 · exact⟨2582,4195,34836,2,by decide+kernel⟩
 · exact⟨13542,11944,188748,9,by decide+kernel⟩
 · exact⟨4028,1458,78262,3,by decide+kernel⟩
 · exact⟨14514,4201,311664,11,by decide+kernel⟩
 · exact⟨1250,0,31013,1,by decide+kernel⟩
 · exact⟨5486,0,174165,5,by decide+kernel⟩
 · exact⟨7743,0,312272,8,by decide+kernel⟩
 · exact⟨2500,0,133247,3,by decide+kernel⟩
 · exact⟨7743,0,475513,10,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem na59:Slide19.Info 2 1 14 22 14 97897000000000000 96702670672 ⟨14,42,23,1,2,88262⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨96702670672,88262,201,3391353,377200⟩) Kq
theorem nll0:Vault19.Window 3 22 14 97897000000000000 0 2903890 3665526 0 0 ⟨10000,52561025000,15486,50295070560,0,0⟩:=
 Vault19.buy na59 ⟨⟨720000,291446,1137241,587557,2768,0,⟨9974798919753396058306,137559125034362888575,0⟩⟩,⟨21215911303345790150757667,868346537,(Aster71.Swell.naa6 13 47225 159406827 20013651 28335 0 37781 454994882855 0xaf1169870b8466e568ce125e1b0c770437a4cc57d804584d21bbdd63c9eb8f3eb349178ff8ee7262bce501974e05fb6e729a95e4d54f75eef088beea642aa6)⟩⟩ Kq
theorem nll1:Vault19.Window 3 22 14 97897000000000000 0 3665527 3760228 0 0 ⟨10000,52561025000,15486,50295070560,0,0⟩:=
 Vault19.buy na59 ⟨⟨720000,293600,1008100,598037,3215,0,⟨10597813267896489856767,119424920940133025520,0⟩⟩,⟨20164492180768209321621455,855685224,(Aster71.Swell.naa6 18 39523 146458962 10603222 19761 2984208 39524 767486873476 0x656db6386543ab13700b5d4cca8d3d9f62f8bc32776c41a716edefe0406b1dd0ca6ce9330543d977250a8008ed8d1a9c4e934508ac8c38c416a23250dd8d4aaf13c110107f7a91d742db652d36fcd2f93a6605d453da4f222b)⟩⟩ Kq
theorem nll2:Vault19.Window 3 22 14 97897000000000000 0 3760229 3854929 0 0 ⟨10000,52561025000,15486,50295070560,0,0⟩:=
 Vault19.buy na59 ⟨⟨720000,297583,1029339,615194,3921,0,⟨11764447316272162322292,86329857067424932101,0⟩⟩,⟨20179040921991314471457664,847435064,(Aster71.Swell.naa6 40 21698 144344017 3625385 10849 661653 29837 315752528971 0x100060e658cd15caa261edda3dc8370c8eea54f9c36d11d1bfe116d995ff54c41d0deffcbfa19e178a5ab0c42c0599f7e2270b06a0cadbdca0a431552baa0f7036ae0f96d3347fecd868947b5dcecc5c772937c28da5e90e880e41f26719d915d175c1cd86008680148bf36fc6ddbbbde57b132dc7c628a2209b5c84cb487082aefef0cc10bc20c8d2d8e3dde906e7f8bd6709d8c5feed6320d4b35dfb3901498217e079c6317bd9fc43faea3e1243ec5e2b0250a1b0e367f0315d262a547fd)⟩⟩ Kq
theorem nll3:Vault19.Window 3 22 14 97897000000000000 0 3854930 3949631 0 0 ⟨10000,52561025000,15486,50295070560,0,0⟩:=
 Vault19.buy na59 ⟨⟨720000,301620,1051384,656253,5660,0,⟨14172884458709060265210,441259977719383503,0⟩⟩,⟨20519532652312604141600422,832296644,(Aster71.Swell.naa6 64 16668 145761486 2147728 7408 480193 22225 156576525175 0x106a313655d8f74c9eba837dc6347d8b44d8c3d093d28acaa4ded1ac4fc815fcb62165ee74c50daad3d473cc928144c9d987a7fe582e7dcdf96a604b04a792535a83b24163acafe87403b03234d4e5259649e2e0695b2ccb5034e16c5981e6b77e3198d9f8242c6dac7b1813065ab92ecc142ed5f664f7e8a590ba2e469cc38545255add9ffdb095d169fbaaabfd5a68d736dcedc848f197c37c1ee849cfbb4e3cb4551b062f56aaf7bdacacd44a6cbb6e157096c477fb7a258da19034d7c89de2af81dee2f5a6ce026b8ecd559322a4e3c80c36ffd369c60b39bd4230bdb955640688bd5da8760ccf6e1b7491d3c8e7a4ea12422842b3f358cc12a72caaf7ac8a94c0547dd059443ddbafa6ea87e9a866fc58390abc0b615e54647d66411d197d2d5a7cbcf63a208c9e)⟩⟩ Kq
theorem nll4:Vault19.Window 3 22 14 97897000000000000 0 3949632 4044332 0 0 ⟨10000,52561025000,15486,50295070560,0,0⟩:=
 Vault19.buy na59 ⟨⟨720000,305657,1037497,657562,5586,0,⟨14663313826065655245202,2681863962064019727,0⟩⟩,⟨21563114673553171000439180,844686958,(Aster71.Swell.naa6 26 29716 147504486 6389515 16981 664 33962 341326828234 0x1166bf97571d258c865515e69fda7cddb01fbc489cb8a6230c42eb600b265b3b59ba4a0e9f6b37722cbdc4e41944e00314563b936650e3615438c517bceb091b68e9ced2a78ce3a837277bc91c81969488f36b2ccb3c1f853a4067ac038127eec23341bf1823bdd09117edc01d8de8c75aeb109d1dd857d3136f1bfe63)⟩⟩ Kq
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nll5:Vault19.Window 3 22 14 97897000000000000 0 4044333 4139034 0 0 ⟨10000,52561025000,15486,50295070560,0,0⟩:=
 Vault19.buy na59 ⟨⟨720000,307621,1029690,662408,5666,0,⟨15082694037860629345522,0,0⟩⟩,⟨22115270731586603776453989,849469425,(Aster71.Swell.naa6 19 34508 148364546 9934987 20705 2768730 41412 790748432628 0x7cdb4d78fda073e1401b9635132ddca951c2c0b5dab9ce83e184a4ed6135fa3c563a89f4c831fc7bb06f58ec4d67a6fa62c53e44e0250beb78a8c87bbb098d865137b74adf27ad20ff900bc74657838cd9563d8de204396ad35a83bcdda6)⟩⟩ Kq
theorem nll6:Vault19.Window 3 22 14 97897000000000000 0 4139035 4233735 0 0 ⟨10000,52561025000,15486,50295070560,0,0⟩:=
 Vault19.buy na59 ⟨⟨720000,311739,1002490,663618,5591,0,⟨15597109760330660131446,2639464810855734930,0⟩⟩,⟨23257971867239158970664255,862141286,(Aster71.Swell.naa6 12 50513 152145037 20621551 30308 3664765 50515 1394221981370 0x11481a2b6373387232d81d24aa80c64a1a0d5abe4769e8ecf9c6b564da497bc40604b2039a41d1b64028f5f46302e2ca8e35ae7caab5085d1a298305bb)⟩⟩ Kq
theorem nll7:Vault19.Window 3 22 14 97897000000000000 0 4233736 4328436 0 0 ⟨10000,52561025000,15486,50295070560,0,0⟩:=
 Vault19.buy na59 ⟨⟨710363,311794,969018,657663,5516,0,⟨15407953171636643862370,495870107911200696,0⟩⟩,⟨23151599665354247817163121,862792984,(Aster71.Swell.naa6 9 60626 153806046 30441784 50522 0 40418 968081144394 0x516780993850521ec23831eeb029ef976f5f96a1a0c85218a374cfb0c34cd60e26b2369d91d0753212a68654bc)⟩⟩ Kq
theorem nll8:Vault19.Window 3 22 14 97897000000000000 0 4328437 4423137 0 0 ⟨10000,52561025000,15486,50295070560,0,0⟩:=
 Vault19.buy na59 ⟨⟨700855,311794,969018,653603,5516,0,⟨15180677762152823310744,0,0⟩⟩,⟨23614488111279512607308211,862450118,[(75783,161171000),(136409,203408496),(197036,256741949),(272819,332061584),(348602,413570576),(439542,521294408),(545639,646980275)]⟩⟩ Kq
theorem nAn5:Vault19.Window 3 22 14 97897000000000000 0 2903890 4423137 0 0 ⟨10000,52561025000,15486,50295070560,0,0⟩:=
 (Vault19.Window.joinL nll0 (Vault19.Window.joinL nll1 (Vault19.Window.joinL nll2 (Vault19.Window.joinL nll3 (Vault19.Window.joinL nll4 (Vault19.Window.joinL nll5 (Vault19.Window.joinL nll6 (Vault19.Window.joinL nll7 nll8))))))))
theorem nq83:Broad19.Jet.Tariff.Valid 22 5 ⟨17,3093,4195,1161,0,130,0,15486,2160401910⟩:=
 ⟨nq7T,by decide,by decide,by decide⟩
theorem nB7z:Track19 3 22 14 97897000000000000 2903890 4423137 ⟨17,3093,4195,1161,0,130,0,15486,2160401910⟩:=
 beginAll (n:=6) nq83 Kq nAn5
theorem now5:Vault19.Low 3 22 14 97897000000000000 2903890 4423137:=
 nB7z.done (by decide) Kq
theorem ns7v:Vault19.Item 3 22 14 97897 4423137:=
 Vault19.conclude (by decide) (by decide) (by decide) now5
theorem nl7J:SlideBounds19.ResidualFrom 3 22 14 97897 4423137:=
 ns7v.discharge (by decide)
end Aster71.Contact.Joint19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq7B:Hexa18.Net 132178 15 3016 3856 1489 0 50 0 15396 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:10+1≤ i
 · exact Hexa18.Shift19.pitch (t:=10) (by decide+kernel) hi hz
 have hl:i≤10:=by omega
 interval_cases i
 · exact⟨4605,0,10790,1,by decide+kernel⟩
 · exact⟨1539,1928,16922,1,by decide+kernel⟩
 · exact⟨4617,3844,62334,3,by decide+kernel⟩
 · exact⟨4617,778,73866,3,by decide+kernel⟩
 · exact⟨1539,1,26162,1,by decide+kernel⟩
 · exact⟨1250,0,31079,1,by decide+kernel⟩
 · exact⟨1079,0,35354,1,by decide+kernel⟩
 · exact⟨3849,0,156936,4,by decide+kernel⟩
 · exact⟨2500,0,133172,3,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem naN4:Slide19.Info 2 1 11 19 11 89078000000000000 88602551067 ⟨11,36,17,1,2,88262⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨88602551067,88262,201,3396535,278800⟩) Kq
theorem nlc4:Vault19.Window 4 19 11 89078000000000000 0 2507905 2854948 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨487118,199023,1055756,393303,2114,0,⟨1620268351762936200819,32692851027841518189,0⟩⟩,⟨2896100861660011949813201,429712187,(Aster71.Swell.naa6 11 30406 91215635 10038465 20270 0 20273 147890399712 0x11ea4a478eddf5baa44de2eb8c2f04744ca44288ac5caeb7c9074049b228c723744fed053d94d5525cfe0f43d7964ef1bc60a21)⟩⟩ Kq
theorem nld4:Vault19.Window 4 19 11 89078000000000000 0 2854949 2940840 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨471224,190168,1020145,389074,2540,0,⟨1483625099795075540258,22240282056260507494,0⟩⟩,⟨2390221651374158371496901,405259279,(Aster71.Swell.naa6 15 23466 85830560 6935598 13409 355496 20115 166734200520 0x912608c3e06606734c76c0b12d124f22a89fc2a2b6906861988db9cab73bbeb20b2851b265e8204056061d72441a22fa39a4b6d700e212dd7a01bef0f0f163d519c387dc8178)⟩⟩ Kq
theorem nld5:Vault19.Window 4 19 11 89078000000000000 0 2940841 2983786 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨471224,191724,1020145,390859,2609,0,⟨1521147496464163068578,22208986602121592532,0⟩⟩,⟨2391882354843301889061747,408124918,(Aster71.Swell.naa6 27 14645 83828429 3444075 8368 383667 14647 94542078782 0x1580913f58bbedfef3db37a133b1bdf14cd19a5f6f895d17e0ca31c04d17db3060d4ed7dbf1a008446b8682b773bc4dadd763cf692080fe21ebe433220388b83b3e44dbdcaf08a36dc489d9797295c5b9f6e5e0cc92ee4686978b0c571666488ae018abb063f102145ac2c9d0108a80589ebefb6aec70eccc610df0)⟩⟩ Kq
theorem nld6:Vault19.Window 4 19 11 89078000000000000 0 2983787 3005259 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨471224,192748,1048766,426175,4654,0,⟨1924948282050712592807,0,0⟩⟩,⟨2420337455719256753186040,401600320,(Aster71.Swell.naa6 27 14723 85101954 3426433 8413 378193 14726 74145704520 0x7c88918d4fa1694a9edf7bb9eb9bf24b28bb220e30b22d1b35a35c3a06f6e6b042f108158cd6f7e486800b811444cd328b3d618ab8cab36372aa33f6fbf93be96071e4fdc32df0bbab554080490ea674580ae8d496ccf9f4a53991a7800dd02fddb838c90823f1536caf53eba1e58ea6bc7751b10ea65ab5a806)⟩⟩ Kq
theorem nld7:Vault19.Window 4 19 11 89078000000000000 0 3005260 3026732 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨471224,192748,1048766,425150,4562,0,⟨1930179555949618958559,45384765499254383,0⟩⟩,⟨2451158686574335596822353,401819096,(Aster71.Swell.naa6 18 20386 86375949 4768521 13591 0 13592 51985254440 0x1af0e24272ee2d964d161de16082754b0dadce128f0b06fbfb34526d17500ed57f6599206b8a4cfe6ed3cd2f206f15b938763dac94da187ff92ff25f2d1716e3b2468738cfb3b3f828f1ae029a56a63e8)⟩⟩ Kq
theorem nld8:Vault19.Window 4 19 11 89078000000000000 0 3026733 3069678 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨471224,193738,1046185,426582,4581,0,⟨1961813600339820851580,77223044745641231,0⟩⟩,⟨2446007014600778952354840,403871802,(Aster71.Swell.naa6 30 14799 85143114 2737239 8456 0 12687 59016409701 0x15a8fb3a3faf0e7582be626712cc092611674570400010a7761c11387776ff58c849673be7272518b2df3d1af7aa9abdd3b97f5ab2a65a7612043e192b6df0ce9eec79c587ca72e7c64387184e922c874dbb9d02d497e381e039f2bc24934a4ceac2f23b5c40115aeb60d50ab89d1288b56303865925c0ded3a7acb93e0bb0ae5cf0f5b3e4000)⟩⟩ Kq
theorem nld9:Vault19.Window 4 19 11 89078000000000000 0 3069679 3112624 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨471224,195293,1046185,428341,4618,0,⟨2007149797934322884597,14626781984291277,0⟩⟩,⟨2532145700750884416895144,407079172,(Aster71.Swell.naa6 19 20655 86674589 4880245 10328 1861715 17215 98727043745 0x3d0b7fac1b40a1671d566a071fa1b2a1c58c87ac7bf1395ee9848101211a185b688bd6018545382dabb18aa601238332ce7dbf0ec01415fe002a744074c22a2f810bf02eb0848d5380459e25c76612b98311df78b76caf)⟩⟩ Kq
theorem nle0:Vault19.Window 4 19 11 89078000000000000 0 3112625 3155570 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨468721,195328,1045889,427416,4607,0,⟨1997292375671227733039,126084634929737444,0⟩⟩,⟨2541508541467004907345666,407157879,(Aster71.Swell.naa6 15 24102 87587504 7169863 13773 356585 20661 166290740313 0x8b76e398376ecb030122b66f9d3d37bd10eb667bfebe98c54df8584074529916ae40a0a2008418495aea6dd257fba16f31ebfc8e8e66620fab7343465150b2b82977bf332741)⟩⟩ Kq
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nle1:Vault19.Window 4 19 11 89078000000000000 0 3155571 3198515 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨464917,195328,1029311,425729,4607,0,⟨1979878343178231720331,0,0⟩⟩,⟨2509846026974102859023582,407123034,(Aster71.Swell.naa6 15 24868 87068638 6208674 14920 0 19896 111999737064 0x5f0bf9bacd48e9d73d56916adf06c3f5ed72374d5fb137907b254f5196b50fc9bd72958c3d06c26e5200775337b7722a5a74395b3c4cf1b98d90af160808d9eae1ef961801)⟩⟩ Kq
theorem nlc5:Vault19.Window 4 19 11 89078000000000000 0 3198516 3241461 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨466218,197626,1039252,426837,4555,0,⟨2050259372281675848740,30786988933928976,0⟩⟩,⟨2658179388858531831655545,412138217,(Aster71.Swell.naa6 10 30192 89680541 13182315 20128 0 25162 285951812822 0x17bfcfd3385b5e2351b1d7ce689437f1d0d64515ca9f6cff07ccef0d421e6f9250b9ba04ec6a26ebce96b27d332e638f)⟩⟩ Kq
theorem nlc6:Vault19.Window 4 19 11 89078000000000000 0 3241462 3284407 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨467386,199249,1020049,429241,4579,0,⟨2105436494985225178669,163693314943070213,0⟩⟩,⟨2754980577125396554541943,415529839,(Aster71.Swell.naa6 8 30440 89275292 16841752 22831 0 22831 214404665295 0x20e41c903007ecce27abef6fff1ddf92a5637467874a351678ec8ff3182cbda8498cbeb893fa)⟩⟩ Kq
theorem nlc7:Vault19.Window 4 19 11 89078000000000000 0 3284408 3370299 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨471224,201916,1031001,434997,4617,0,⟨2219408663890896887216,514754485100207015,0⟩⟩,⟨2711705752156629688311000,421129659,(Aster71.Swell.naa6 35 13220 85316720 2635856 6610 779448 15426 87049812708 0xf572bfacd032db329daf9072e0854a6b943a900763a9c22cdd9a67fad516da7a078561d4cbeb9f577a7bd3fe7ff1dda73ac3b0258564e82b7288afe2d7cd9663174d445f6dcdc04a16674ababebc481501457b84bdb90cce95cdaa9e61f8cbf867392c84662a8715c0bf0817cfe38676087648cdd84b2fa75712586412f55e93b374d82fe1e081be22fd8e014dc45d08a22b5b8603d0fb02128fc9673b0f67)⟩⟩ Kq
theorem nlc8:Vault19.Window 4 19 11 89078000000000000 0 3370300 3456191 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨471140,203444,1004010,436453,4581,0,⟨2288827407497300181064,99823317956183622,0⟩⟩,⟨2815671307106350478948624,424463873,(Aster71.Swell.naa6 16 21518 86250508 7041292 14345 0 21519 172000355607 0x24334664458f12724711951e85e1ee475fba89738b9b996d2dd314510876ff3dfff5822dd4d5d7c7fa9d4b20e9415df3cb9ef3897c7e97ddbbecc5cc2fef0eb17a50f7e95bb21cd5819d91)⟩⟩ Kq
theorem nlc9:Vault19.Window 4 19 11 89078000000000000 0 3456192 3542082 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨464917,203444,1004010,434086,4581,0,⟨2259581085708774435305,0,0⟩⟩,⟨2862413125080815176595144,424406563,(Aster71.Swell.naa6 9 31081 89343898 12310082 23311 0 23313 210650533002 0x5c9a6ce2c5a4086fe58b49b2ff63e2099a0464df51ceffb8e02b387d1a924b40b2b262264ba4eae7b1f30)⟩⟩ Kq
theorem nld0:Vault19.Window 4 19 11 89078000000000000 0 3542083 3627974 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨487118,217400,1027493,456528,4772,0,⟨2869050078872983813246,0,0⟩⟩,⟨3735245646507121109077474,453756155,[(41517,97222669),(74731,118619861),(107944,146380685),(149462,185644708),(190979,227484548),(240800,279930519),(307227,351725887)]⟩⟩ Kq
theorem nld1:Vault19.Window 4 19 11 89078000000000000 0 3627975 3713865 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨487118,217400,1027493,458827,4772,0,⟨2902939787491292759752,81198468002481395,0⟩⟩,⟨3886853688458158522025074,453756155,[(49820,101726963),(99641,139038013),(149462,185644708),(211738,249088844),(286469,329166179)]⟩⟩ Kq
theorem nld2:Vault19.Window 4 19 11 89078000000000000 0 3713866 3799757 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨517840,240170,1884759,490211,5076,0,⟨4053446729568496232712,372329739703943362,0⟩⟩,⟨6307994744948810725525378,506976226,[(68798,143384346),(137597,193988869),(206395,257926361),(302713,357979444)]⟩⟩ Kq
theorem nld3:Vault19.Window 4 19 11 89078000000000000 0 3799758 3885648 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 Vault19.buy naN4 ⟨⟨510909,240170,1884759,487561,5076,0,⟨4001961803224812894976,163136662210363541,0⟩⟩,⟨6488600163446511231551875,506885715,[(88062,155191612),(176124,228613088),(286202,340295863)]⟩⟩ Kq
theorem nAj3:Vault19.Window 4 19 11 89078000000000000 0 2507905 3885648 0 0 ⟨10000,46569665304,15396,45196560000,0,0⟩:=
 (Vault19.Window.joinL nlc4 (Vault19.Window.joinL nld4 (Vault19.Window.joinL nld5 (Vault19.Window.joinL nld6 (Vault19.Window.joinL nld7 (Vault19.Window.joinL nld8 (Vault19.Window.joinL nld9 (Vault19.Window.joinL nle0 (Vault19.Window.joinL nle1 (Vault19.Window.joinL nlc5 (Vault19.Window.joinL nlc6 (Vault19.Window.joinL nlc7 (Vault19.Window.joinL nlc8 (Vault19.Window.joinL nlc9 (Vault19.Window.joinL nld0 (Vault19.Window.joinL nld1 (Vault19.Window.joinL nld2 nld3)))))))))))))))))
theorem nq8J:Broad19.Jet.Tariff.Valid 19 4 ⟨15,3016,3856,1489,0,50,0,15396,2160360000⟩:=
 ⟨nq7B,by decide,by decide,by decide⟩
theorem nB7f:Track19 4 19 11 89078000000000000 2507905 3885648 ⟨15,3016,3856,1489,0,50,0,15396,2160360000⟩:=
 beginAll (n:=9) nq8J Kq nAj3
theorem nov3:Vault19.Low 4 19 11 89078000000000000 2507905 3885648:=
 nB7f.done (by decide) Kq
theorem ns65:Vault19.Item 4 19 11 89078 3885648:=
 Vault19.conclude (by decide) (by decide) (by decide) nov3
theorem nl7g:SlideBounds19.ResidualFrom 3 19 11 89078 3885648:=
 ns65.discharge (by decide)
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq7C:Hexa18.Net 132178 16 3205 3056 1056 472 385 0 15442 2119930765:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:13+1≤ i
 · exact Hexa18.Shift19.pitch (t:=13) (by decide+kernel) hi hz
 have hl:i≤13:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1441,1764,17118,1,by decide+kernel⟩
 · exact⟨5031,3292,59814,3,by decide+kernel⟩
 · exact⟨5000,0,69907,3,by decide+kernel⟩
 · exact⟨15977,1682,286958,11,by decide+kernel⟩
 · exact⟨1250,0,30129,1,by decide+kernel⟩
 · exact⟨1000,0,36379,1,by decide+kernel⟩
 · exact⟨7721,0,301944,8,by decide+kernel⟩
 · exact⟨2500,0,129044,3,by decide+kernel⟩
 · exact⟨5000,0,344436,7,by decide+kernel⟩
 · exact⟨7721,0,550854,11,by decide+kernel⟩
 · exact⟨625,0,55692,1,by decide+kernel⟩
theorem nq7D:Hexa18.Net 132178 16 3144 3733 1365 393 0 0 15885 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:13+1≤ i
 · exact Hexa18.Shift19.pitch (t:=13) (by decide+kernel) hi hz
 have hl:i≤13:=by omega
 interval_cases i
 · exact⟨4509,0,10982,1,by decide+kernel⟩
 · exact⟨1365,2063,17270,1,by decide+kernel⟩
 · exact⟨4509,3988,62946,3,by decide+kernel⟩
 · exact⟨4095,1396,77808,3,by decide+kernel⟩
 · exact⟨30594,7255,603080,22,by decide+kernel⟩
 · exact⟨1250,0,31097,1,by decide+kernel⟩
 · exact⟨5491,0,174460,5,by decide+kernel⟩
 · exact⟨15885,0,610008,16,by decide+kernel⟩
 · exact⟨2500,0,133514,3,by decide+kernel⟩
 · exact⟨5491,0,329334,7,by decide+kernel⟩
 · exact⟨5000,0,358303,7,by decide+kernel⟩
 · exact⟨625,0,57704,1,by decide+kernel⟩
theorem nq7E:Hexa18.Net 132178 16 2852 2766 1357 0 556 0 14679 2119930765:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:9+1≤ i
 · exact Hexa18.Shift19.pitch (t:=9) (by decide+kernel) hi hz
 have hl:i≤9:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1913,1383,16174,1,by decide+kernel⟩
 · exact⟨5739,2348,56820,3,by decide+kernel⟩
 · exact⟨5000,0,69776,3,by decide+kernel⟩
 · exact⟨14679,0,263167,10,by decide+kernel⟩
 · exact⟨4893,0,122759,4,by decide+kernel⟩
 · exact⟨1000,0,36271,1,by decide+kernel⟩
 · exact⟨14679,0,628040,16,by decide+kernel⟩
theorem nq7F:Hexa18.Net 132178 16 2965 3516 1758 0 1 0 15275 2160387171:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:9+1≤ i
 · exact Hexa18.Shift19.pitch (t:=9) (by decide+kernel) hi hz
 have hl:i≤9:=by omega
 interval_cases i
 · exact⟨4725,0,10550,1,by decide+kernel⟩
 · exact⟨1759,1758,16482,1,by decide+kernel⟩
 · exact⟨1759,988,19998,1,by decide+kernel⟩
 · exact⟨5275,0,68902,3,by decide+kernel⟩
 · exact⟨3055,0,52683,2,by decide+kernel⟩
 · exact⟨1250,0,31059,1,by decide+kernel⟩
 · exact⟨1055,0,35934,1,by decide+kernel⟩
 · exact⟨15275,0,630344,16,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem na9S:Slide19.Info 2 1 11 20 11 89785000000000000 89275688626 ⟨11,38,17,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨89275688626,88277,223,3773927,278800⟩) Kq
theorem nlg1:Vault19.Window 4 20 11 89785000000000000 0 2639900 2964552 0 0 ⟨10000,48539635024,15442,46912198415,0,0⟩:=
 Vault19.buy na9S ⟨⟨781200,314612,1575577,625108,2989,0,⟨10198040590453153731503,226494537783145128676,0⟩⟩,⟨19562993971240793450339767,687072903,[(60082,148836784),(120164,190464934),(168229,234696263),(228311,295444296),(288394,358786160),(360492,436319929),(444607,529729247)]⟩⟩ Kq
theorem nlg2:Vault19.Window 4 20 11 89785000000000000 0 2964553 3125049 0 0 ⟨10000,48539635024,15442,46912198415,0,0⟩:=
 Vault19.buy na9S ⟨⟨781200,325224,1628721,643435,3868,0,⟨11750652587670291959397,201715184964752147283,0⟩⟩,⟨19719611984147612366246027,698726529,(Aster71.Swell.naa6 22 31941 141915910 7114393 17745 0 24845 215796912160 0x13f7260dba8e3f127c1470e84499e545fe229493fe945e9e5a910e2afbe200d9447e8e6effd1f7abfa67c9baa70cb73d1e321afdc7847b2fb50fda952fa892a5cbe1d59a986e5373d77285faeb99e53bfc4a52f351803cefafb97175a338885c551146835bc6d7fe)⟩⟩ Kq
theorem nlg3:Vault19.Window 4 20 11 89785000000000000 0 3125050 3165173 0 0 ⟨10000,48539635024,15442,46912198415,0,0⟩:=
 Vault19.buy na9S ⟨⟨781200,325224,1684700,668659,5220,0,⟨13074282970576544356914,130809424055184484502,0⟩⟩,⟨19393418129051699227693446,688064954,(Aster71.Swell.naa6 42 20961 142041506 2970303 9316 747863 20963 197320211955 0xf116245353a290248c52ec5118da74e93db2e6475047078ae6162173318ba0fe3354e684ec685e1a9d52ec3d98e8a7ea64d9527052a8c07b0231aa9980177500241ae2594f3ef80f016b1eef630e1b54e865c792de5518ad6ce8e32b99757a5936e4afd5c44001406e87d144929ac8159241fb2aea5c718d790468728411122b7edf694852e26d6ebcd9641fe782b92bf96095056b50375c592738182cf61c51a40d3fe12fd775f4402be9c7dd29e3ad3c82f72c5dd25c26743f7252ac072e1dd75fd8aad3)⟩⟩ Kq
theorem nlg4:Vault19.Window 4 20 11 89785000000000000 0 3165174 3205297 0 0 ⟨10000,48539635024,15442,46912198415,0,0⟩:=
 Vault19.buy na9S ⟨⟨781200,325224,1707556,711162,7486,0,⟨15477326438851190989351,2395951375755091738,0⟩⟩,⟨19300500764472821055565684,679210022,(Aster71.Swell.naa6 54 16303 142331902 1895236 6987 903120 18634 112402691786 0x50a99159d08c5d72b56d7541703178dfd370eda2d8952cc0168b95911dc15001598797fb651c1c612fde5493c53ff139ad1d9341a4e50248de59c5587467f6a00dcd1442eba83c5d6432bdc0fa20ef8d95c0599777c0355108bddbdc4a69951e3211ff829cb2673f586d50af1e310d612af1a2c2d739b14d133f939a4f2beeb782efb15b213d246c12b0a37a1cbd72ca4091c0176ed5270fa5c686ffc9947f7571c452d8f3bf8a46869931e293cff0bc6f0191e64c3a8bd2c6b6b59646798ee7cc770999076a419b1fb7c9747c91804fe1e97b50fca88294e54b0318f41c686bacd38a867deed5ebff6cdb32648baf8d5dc1dad0277dccac)⟩⟩ Kq
theorem nlg5:Vault19.Window 4 20 11 89785000000000000 0 3205298 3245421 0 0 ⟨10000,48539635024,15442,46912198415,0,0⟩:=
 Vault19.buy na9S ⟨⟨781200,329518,1709501,713511,7522,0,⟨15941023285383073395157,4714521385452299887,0⟩⟩,⟨20409060256198795760416494,688251298,(Aster71.Swell.naa6 21 29044 145124264 7202055 17426 667017 29046 208804490592 0x32ef77ed3ff6cc627904e3c7e04405ca47c75a7e151b1267aed2b2dde3d39a24bbd9963d303b1ecb87b647e86e5e1d71c4b68a57eeb64683d99bd668fc44e1da197d87980e090b0e75c566e455eec4b1945c5edee9ff6eca6d3b67de168d79e71a43b7)⟩⟩ Kq
theorem nlg6:Vault19.Window 4 20 11 89785000000000000 0 3245422 3285545 0 0 ⟨10000,48539635024,15442,46912198415,0,0⟩:=
 Vault19.buy na9S ⟨⟨781200,329577,1709501,715204,7522,0,⟨16030725846481622972584,5232262368208773613,0⟩⟩,⟨20743997062368374120504833,688376686,(Aster71.Swell.naa6 14 41960 148627381 14723310 25176 0 33569 319302386287 0x8250800ddc42275a9ed5db71c08a9d4f9a4f9ae19028842d55368420589c92e2615c3c0c9cc5a9630c4fdda8a6b53c7dfa64c3f5ad66edd52d4e24b3c68111d83e7f8b)⟩⟩ Kq
theorem nAk3:Vault19.Window 4 20 11 89785000000000000 0 2639900 3285545 0 0 ⟨10000,48539635024,15442,46912198415,0,0⟩:=
 (Vault19.Window.joinL nlg1 (Vault19.Window.joinL nlg2 (Vault19.Window.joinL nlg3 (Vault19.Window.joinL nlg4 (Vault19.Window.joinL nlg5 nlg6)))))
theorem nq8M:Broad19.Jet.Tariff.Valid 20 4 ⟨16,3205,3056,1056,472,385,0,15442,2119930765⟩:=
 ⟨nq7C,by decide,by decide,by decide⟩
theorem nB7i:Track19 4 20 11 89785000000000000 2639900 3285545 ⟨16,3205,3056,1056,472,385,0,15442,2119930765⟩:=
 beginAll (n:=9) nq8M Kq nAk3
theorem nm1F:Slide19.Info 2 1 11 20 11 89785000000000000 89275688626 ⟨11,38,17,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨89275688626,88277,223,3773927,278800⟩) Kq
theorem nlg7:Vault19.Window 4 20 11 89785000000000000 1 2639900 3285545 132178 164654 ⟨10000,48211530568,15885,45512600000,2119930765,15442⟩:=
 Vault19.buy nm1F ⟨⟨483495,213390,1936602,563345,5076,24,⟨4394905389749773339183,1206831065685440386,1945395461607529050849⟩⟩,⟨5791965081026674518997698,452858397,[(195607,246494813)]⟩⟩ Kq
theorem nAk4:Vault19.Window 4 20 11 89785000000000000 1 2639900 3285545 132178 164654 ⟨10000,48211530568,15885,45512600000,2119930765,15442⟩:=
 nlg7
theorem nq8N:Broad19.Jet.Tariff.Valid 20 4 ⟨16,3144,3733,1365,393,0,0,15885,2160360000⟩:=
 ⟨nq7D,by decide,by decide,by decide⟩
theorem nB7j:Track19 4 20 11 89785000000000000 2639900 3285545 ⟨16,3144,3733,1365,393,0,0,15885,2160360000⟩:=
 nB7i.next (m:=164654) (n:=5) Kq nq8N Kq nAk4
theorem nov5:Vault19.Low 4 20 11 89785000000000000 2639900 3285545:=
 nB7j.done (by decide) Kq
theorem ncn6:Slide19.Info 2 1 11 20 11 89785000000000000 89275688626 ⟨11,38,17,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨89275688626,88277,223,3773927,278800⟩) Kq
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nlg8:Vault19.Window 4 20 11 89785000000000000 0 3285546 3446042 0 0 ⟨10000,44212585816,14679,44906161475,0,0⟩:=
 Vault19.buy ncn6 ⟨⟨720000,306460,1323167,575936,2376,0,⟨8061801880721614672610,207093345760091421692,0⟩⟩,⟨15935307592469341524090282,680129229,[(46820,131064849),(93640,161617216),(128755,192418183),(175575,238311522),(222396,286789708),(269216,336509618),(327741,399569723),(386267,467747470),(456497,552697614)]⟩⟩ Kq
theorem nlg9:Vault19.Window 4 20 11 89785000000000000 0 3446043 3606538 0 0 ⟨10000,44212585816,14679,44906161475,0,0⟩:=
 Vault19.buy ncn6 ⟨⟨720000,316797,1278536,575782,2264,0,⟨8521246092459559327103,231487061402432614207,0⟩⟩,⟨18183676332499188257269230,708094507,[(72599,146249833),(127048,191615470),(181498,245301022),(254097,321400745),(344846,420651151),(435595,531201534)]⟩⟩ Kq
theorem nlh0:Vault19.Window 4 20 11 89785000000000000 0 3606539 3927530 0 0 ⟨10000,44212585816,14679,44906161475,0,0⟩:=
 Vault19.buy ncn6 ⟨⟨720000,321293,1137241,566798,1678,0,⟨8287796103567312855653,269038225495351568043,0⟩⟩,⟨19225547168396958636002520,747471318,[(73629,150200237),(128851,198535974),(202481,273053233),(276111,351308877),(349740,444096203),(441777,560773002)]⟩⟩ Kq
theorem nAk5:Vault19.Window 4 20 11 89785000000000000 0 3285546 3927530 0 0 ⟨10000,44212585816,14679,44906161475,0,0⟩:=
 (Vault19.Window.joinL nlg8 (Vault19.Window.joinL nlg9 nlh0))
theorem nq8O:Broad19.Jet.Tariff.Valid 20 4 ⟨16,2852,2766,1357,0,556,0,14679,2119930765⟩:=
 ⟨nq7E,by decide,by decide,by decide⟩
theorem nB7k:Track19 4 20 11 89785000000000000 3285546 3927530 ⟨16,2852,2766,1357,0,556,0,14679,2119930765⟩:=
 beginAll (n:=5) nq8O Kq nAk5
theorem nm1G:Slide19.Info 2 1 11 20 11 89785000000000000 89275688626 ⟨11,38,17,1,2,88277⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨89275688626,88277,223,3773927,278800⟩) Kq
theorem nlh1:Vault19.Window 4 20 11 89785000000000000 1 3285546 3927530 132178 166343 ⟨10000,45911617400,15275,45051954736,2119930765,14679⟩:=
 Vault19.buy nm1G ⟨⟨463889,210534,1936602,558868,4875,24,⟨4260134054538110208359,506201417625284731,1817171686247482113868⟩⟩,⟨5339402104728060409657027,447229158,[(192989,243381356)]⟩⟩ Kq
theorem nAk6:Vault19.Window 4 20 11 89785000000000000 1 3285546 3927530 132178 166343 ⟨10000,45911617400,15275,45051954736,2119930765,14679⟩:=
 nlh1
theorem nq8P:Broad19.Jet.Tariff.Valid 20 4 ⟨16,2965,3516,1758,0,1,0,15275,2160387171⟩:=
 ⟨nq7F,by decide,by decide,by decide⟩
theorem nB7l:Track19 4 20 11 89785000000000000 3285546 3927530 ⟨16,2965,3516,1758,0,1,0,15275,2160387171⟩:=
 nB7k.next (m:=166343) (n:=4) Kq nq8P Kq nAk6
theorem nov6:Vault19.Low 4 20 11 89785000000000000 3285546 3927530:=
 nB7l.done (by decide) Kq
theorem ns7c:Vault19.Item 4 20 11 89785 3927530:=
 Vault19.conclude (by decide) (by decide) (by decide) (nov5.glue nov6)
theorem nl7o:SlideBounds19.ResidualFrom 3 20 11 89785 3927530:=
 ns7c.discharge (by decide)
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq7G:Hexa18.Net 132178 16 3351 4477 0 0 724 0 15201 2138355192:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:9+1≤ i
 · exact Hexa18.Shift19.pitch (t:=9) (by decide+kernel) hi hz
 have hl:i≤9:=by omega
 interval_cases i
 · exact⟨4799,0,10402,1,by decide+kernel⟩
 · exact⟨4397,10804,91206,5,by decide+kernel⟩
 · exact⟨14397,10804,183618,9,by decide+kernel⟩
 · exact⟨4598,603,73417,3,by decide+kernel⟩
 · exact⟨29598,6407,609648,22,by decide+kernel⟩
 · exact⟨1250,0,30402,1,by decide+kernel⟩
 · exact⟨9397,1005,378492,10,by decide+kernel⟩
 · exact⟨15201,0,616809,16,by decide+kernel⟩
theorem nq7H:Hexa18.Net 132178 16 3482 4452 1033 0 0 0 15486 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:9+1≤ i
 · exact Hexa18.Shift19.pitch (t:=9) (by decide+kernel) hi hz
 have hl:i≤9:=by omega
 interval_cases i
 · exact⟨4515,0,10970,1,by decide+kernel⟩
 · exact⟨1033,2226,17934,1,by decide+kernel⟩
 · exact⟨4515,3980,62910,3,by decide+kernel⟩
 · exact⟨4030,1455,78245,3,by decide+kernel⟩
 · exact⟨14517,4196,311614,11,by decide+kernel⟩
 · exact⟨1250,0,30970,1,by decide+kernel⟩
 · exact⟨1033,64,36178,1,by decide+kernel⟩
 · exact⟨7743,0,310184,8,by decide+kernel⟩
theorem nq7I:Hexa18.Net 132178 16 3266 4148 0 0 862 0 15010 2123606657:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:9+1≤ i
 · exact Hexa18.Shift19.pitch (t:=9) (by decide+kernel) hi hz
 have hl:i≤9:=by omega
 interval_cases i
 · exact⟨4990,0,10020,1,by decide+kernel⟩
 · exact⟨994,2008,18012,1,by decide+kernel⟩
 · exact⟨14970,10040,180180,9,by decide+kernel⟩
 · exact⟨1660,10,23390,1,by decide+kernel⟩
 · exact⟨14990,2535,300240,11,by decide+kernel⟩
 · exact⟨1250,0,30020,1,by decide+kernel⟩
 · exact⟨997,5,36092,1,by decide+kernel⟩
 · exact⟨7505,0,307545,8,by decide+kernel⟩
theorem nq7J:Hexa18.Net 132178 16 3480 4969 0 0 517 0 15486 2160385925:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:8+1≤ i
 · exact Hexa18.Shift19.pitch (t:=8) (by decide+kernel) hi hz
 have hl:i≤8:=by omega
 interval_cases i
 · exact⟨4514,0,10972,1,by decide+kernel⟩
 · exact⟨3542,11944,92916,5,by decide+kernel⟩
 · exact⟨13542,11944,188748,9,by decide+kernel⟩
 · exact⟨4028,1458,78262,3,by decide+kernel⟩
 · exact⟨14514,4201,311664,11,by decide+kernel⟩
 · exact⟨1250,0,30972,1,by decide+kernel⟩
 · exact⟨4271,1215,202356,5,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nbr5:Slide19.Info 2 1 12 20 12 92048000000000000 91384234866 ⟨12,38,19,1,2,88261⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨91384234866,88261,200,3376672,311600⟩) Kq
theorem nlh2:Vault19.Window 3 20 12 92048000000000000 0 2639900 3002340 0 0 ⟨10000,45638399336,15201,44699443072,0,0⟩:=
 Vault19.buy nbr5 ⟨⟨720000,287368,1299052,576472,2722,0,⟨7927387059959884906834,150989370316016147616,0⟩⟩,⟨15791950310778856712151609,696839815,(Aster71.Swell.naa6 8 47894 138595363 29289034 35921 0 35922 586398307542 0x1acf7530c9b2e6ba271bf913e0f6bb7e4afff0eeb0846d423bfeef1d43daf722b3c7c61ea8926d6)⟩⟩ Kq
theorem nlh3:Vault19.Window 3 20 12 92048000000000000 0 3002341 3181730 0 0 ⟨10000,45638399336,15201,44699443072,0,0⟩:=
 Vault19.buy nbr5 ⟨⟨720000,287368,1321662,588374,3228,0,⟨8389185767053444750087,131674830093254184132,0⟩⟩,⟨14857487218613280758466226,686192793,(Aster71.Swell.naa6 21 33157 134368538 8103719 16578 745942 27633 202808369082 0x1b9fbf205aa418992f81d3f5dedea2dd947f13ae0400ef48da9580fad169cc4e7b81e40d80c03678a04504d2268ea1c43717036973f28778a5d3d58189e57d599795051761644b86a34ec8f44c87e841e91ccd0982ebf800c62faf48e1e2cacbd37864)⟩⟩ Kq
theorem nlh4:Vault19.Window 3 20 12 92048000000000000 0 3181731 3271425 0 0 ⟨10000,45638399336,15201,44699443072,0,0⟩:=
 Vault19.buy nbr5 ⟨⟨720000,293085,1303165,587751,3136,0,⟨8679525215535217303867,141626498792941977822,0⟩⟩,⟨15356317155611552334950919,702222937,(Aster71.Swell.naa6 44 18317 131065983 2837703 9158 451553 20609 178747091686 0x19a9f47273f0be6fac85d64690f2a867fbb8051c788e36a83353b98ead6eb550ed6a0c35d842a17694f25686c90fd330769fb0858beb373caa2ac03415f65ce66c539ae6039567ebd63635e4702054ae608a8198d5bee0dc9d8d16e41ab006e019eabfe853ed366bf4ceb11e47ba01e807fb6c9e1a6d0388b71e8188e850500b3e2870ae69dfaf18b7dc0caa5eca734042e946e6d02e079cb2859e972acdbcc4863599643b2dfe539ebcc7f52cf2ceb289dcf23fdb6e3b02ba003025d4e323169c36bc7922786b31ca7758dd8fde)⟩⟩ Kq
theorem nlh5:Vault19.Window 3 20 12 92048000000000000 0 3271426 3316273 0 0 ⟨10000,45638399336,15201,44699443072,0,0⟩:=
 Vault19.buy nbr5 ⟨⟨720000,297061,1384529,631372,5407,0,⟨10772914230714715075219,48780079105692708882,0⟩⟩,⟨16085666453532797118904112,687742451,(Aster71.Swell.naa6 22 28563 137513680 7349197 17138 720698 28565 398237919160 0xd9bdce1925e5d138e714a38d196c4c45994dbbc6cad38060f6d5ac2f0094070b520fb31753451e83c599729ce594bde8ee0b66fd48e0959dc7f317001b99ea1d7c8131e283293bc1f80ba8cfa6919ff3a144ed391bc32ddb7c2cc420c65f09bbdb92e7951c9cc8306263)⟩⟩ Kq
theorem nlh6:Vault19.Window 3 20 12 92048000000000000 0 3316274 3361120 0 0 ⟨10000,45638399336,15201,44699443072,0,0⟩:=
 Vault19.buy nbr5 ⟨⟨720000,297061,1403061,652533,6443,0,⟨11698628285652179350702,3498359343623494191,0⟩⟩,⟨16120361301100905900987254,682634508,(Aster71.Swell.naa6 21 34276 139794975 8319318 17138 1075497 28565 437982317515 0x114feaae5d1b16e74348de631d325aa635cf5a7eb3e4a89a09148a4d3256899d24a6a983cd01b1005ea4fae7fa1f5272132b0e691471249e98dd6d774dc995bee6a0e35052bdcf7c022bb0e11759a4ea764eca8c87dfb62747fa8bc553b6a9cb2b04c729cbfe)⟩⟩ Kq
theorem nAk7:Vault19.Window 3 20 12 92048000000000000 0 2639900 3361120 0 0 ⟨10000,45638399336,15201,44699443072,0,0⟩:=
 (Vault19.Window.joinL nlh2 (Vault19.Window.joinL nlh3 (Vault19.Window.joinL nlh4 (Vault19.Window.joinL nlh5 nlh6))))
theorem nq8Q:Broad19.Jet.Tariff.Valid 20 4 ⟨16,3351,4477,0,0,724,0,15201,2138355192⟩:=
 ⟨nq7G,by decide,by decide,by decide⟩
theorem nB7m:Track19 3 20 12 92048000000000000 2639900 3361120 ⟨16,3351,4477,0,0,724,0,15201,2138355192⟩:=
 beginAll (n:=4) nq8Q Kq nAk7
theorem nm1H:Slide19.Info 2 1 12 20 12 92048000000000000 91384234866 ⟨12,38,19,1,2,88261⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨91384234866,88261,200,3376672,311600⟩) Kq
theorem nlh7:Vault19.Window 3 20 12 92048000000000000 1 2639900 3361120 132178 163957 ⟨10000,50377713456,15486,48740160000,2138355192,15201⟩:=
 Vault19.buy nm1H ⟨⟨517840,219180,1936602,610813,5026,29,⟨5969211073363250760634,0,2847170200797920553740⟩⟩,⟨7952049870490963091696381,509495165,[(219180,277071669)]⟩⟩ Kq
theorem nAk8:Vault19.Window 3 20 12 92048000000000000 1 2639900 3361120 132178 163957 ⟨10000,50377713456,15486,48740160000,2138355192,15201⟩:=
 nlh7
theorem nq8R:Broad19.Jet.Tariff.Valid 20 4 ⟨16,3482,4452,1033,0,0,0,15486,2160360000⟩:=
 ⟨nq7H,by decide,by decide,by decide⟩
theorem nB7n:Track19 3 20 12 92048000000000000 2639900 3361120 ⟨16,3482,4452,1033,0,0,0,15486,2160360000⟩:=
 nB7m.next (m:=163957) (n:=12) Kq nq8R Kq nAk8
theorem nov7:Vault19.Low 3 20 12 92048000000000000 2639900 3361120:=
 nB7n.done (by decide) Kq
theorem ncn7:Slide19.Info 2 1 12 20 12 92048000000000000 91384234866 ⟨12,38,19,1,2,88261⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨91384234866,88261,200,3376672,311600⟩) Kq
theorem nlh8:Vault19.Window 3 20 12 92048000000000000 0 3361121 3719900 0 0 ⟨10000,48915693008,15010,48446133256,0,0⟩:=
 Vault19.buy ncn7 ⟨⟨729637,304449,1137241,575286,1837,0,⟨8564144661927747153820,224966978898503951397,0⟩⟩,⟨17959258792236349345263146,781683987,(Aster71.Swell.naa6 33 21746 132296347 6052979 10873 1874471 25372 283404783304 0xaf6391fd27d0c013f8aecb25a9dfafd74d2b8814ced79979782bb55a9996bbd4265ed342d4022b49dbf3c69a76876825acee02d6294d05de79e9e47346301c711fee2e55ba5ea8b7a1ad45565349b2474550ec6c4b71389e2c80d81f858b9ef472355387301bad56ba774d36a8469443f6693da8826b8774a046d4d66f7d7d2a4d2f5b83a4caaf85b5b180da28e4308a18a34ceae7b5cf104e03cd3a75)⟩⟩ Kq
theorem nlh9:Vault19.Window 3 20 12 92048000000000000 0 3719901 3899290 0 0 ⟨10000,48915693008,15010,48446133256,0,0⟩:=
 Vault19.buy ncn7 ⟨⟨729637,319185,1137241,588400,2346,0,⟨9993920919772360617787,226222797637294037684,0⟩⟩,⟨20572923008981107952900432,793402041,(Aster71.Swell.naa6 11 44331 134781448 20791511 35465 0 35466 390595995432 0xbec2b6f1f5daac8582cf2c45aa238bc6703b8da6b61dfba80391fdd51c202fe8be3f56b942f24bc4d064b48493b0df5c2e29c3eb60)⟩⟩ Kq
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nli0:Vault19.Window 3 20 12 92048000000000000 0 3899291 4078680 0 0 ⟨10000,48915693008,15010,48446133256,0,0⟩:=
 Vault19.buy ncn7 ⟨⟨729637,329951,1137241,594487,2507,0,⟨10927009214638038713135,237948385416296820617,0⟩⟩,⟨22894139226036058762359302,815431210,[(54991,139998712),(96235,167529554),(137479,203685634),(192471,258017802),(247463,315376116),(302455,374130138),(357446,442012657),(426186,526874454),(522422,645688556)]⟩⟩ Kq
theorem nAk9:Vault19.Window 3 20 12 92048000000000000 0 3361121 4078680 0 0 ⟨10000,48915693008,15010,48446133256,0,0⟩:=
 (Vault19.Window.joinL nlh8 (Vault19.Window.joinL nlh9 nli0))
theorem nq8S:Broad19.Jet.Tariff.Valid 20 4 ⟨16,3266,4148,0,0,862,0,15010,2123606657⟩:=
 ⟨nq7I,by decide,by decide,by decide⟩
theorem nB7o:Track19 3 20 12 92048000000000000 3361121 4078680 ⟨16,3266,4148,0,0,862,0,15010,2123606657⟩:=
 beginAll (n:=12) nq8S Kq nAk9
theorem nm1I:Slide19.Info 2 1 12 20 12 92048000000000000 91384234866 ⟨12,38,19,1,2,88261⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨91384234866,88261,200,3376672,311600⟩) Kq
theorem nli1:Vault19.Window 3 20 12 92048000000000000 1 3361121 4078680 132178 165344 ⟨10000,46690658096,15486,45051934800,2123606657,15010⟩:=
 Vault19.buy nm1I ⟨⟨535307,234669,1936602,635930,4936,28,⟨7451766667859223632611,5742248150322347450,3300707311236055609518⟩⟩,⟨10016160151259945215643993,544953204,[(234669,294637929)]⟩⟩ Kq
theorem nAl0:Vault19.Window 3 20 12 92048000000000000 1 3361121 4078680 132178 165344 ⟨10000,46690658096,15486,45051934800,2123606657,15010⟩:=
 nli1
theorem nq8T:Broad19.Jet.Tariff.Valid 20 4 ⟨16,3480,4969,0,0,517,0,15486,2160385925⟩:=
 ⟨nq7J,by decide,by decide,by decide⟩
theorem nB7p:Track19 3 20 12 92048000000000000 3361121 4078680 ⟨16,3480,4969,0,0,517,0,15486,2160385925⟩:=
 nB7o.next (m:=165344) (n:=4) Kq nq8T Kq nAl0
theorem nov8:Vault19.Low 3 20 12 92048000000000000 3361121 4078680:=
 nB7p.done (by decide) Kq
theorem ns7d:Vault19.Item 3 20 12 92048 4078680:=
 Vault19.conclude (by decide) (by decide) (by decide) (nov7.glue nov8)
theorem nl7p:SlideBounds19.ResidualFrom 3 20 12 92048 4078680:=
 ns7d.discharge (by decide)
end Aster71.Contact.Joint19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq7U:Hexa18.Net 132178 16 2138 4564 458 0 794 0 15817 2185894064:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨4184,0,11632,1,by decide+kernel⟩
 · exact⟨1252,2282,17496,1,by decide+kernel⟩
 · exact⟨12552,13264,194688,9,by decide+kernel⟩
 · exact⟨3756,2060,81156,3,by decide+kernel⟩
 · exact⟨28372,10709,639116,22,by decide+kernel⟩
 · exact⟨1250,0,31634,1,by decide+kernel⟩
 · exact⟨15817,0,487290,14,by decide+kernel⟩
 · exact⟨15817,0,626520,16,by decide+kernel⟩
 · exact⟨2500,0,136100,3,by decide+kernel⟩
 · exact⟨15817,0,957180,20,by decide+kernel⟩
 · exact⟨5000,0,367170,7,by decide+kernel⟩
 · exact⟨5816,0,517406,9,by decide+kernel⟩
 · exact⟨15817,0,1583393,26,by decide+kernel⟩
 · exact⟨5000,0,595134,9,by decide+kernel⟩
 · exact⟨15817,0,2083684,30,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nbK2:Slide19.Info 2 1 17 22 17 103314000000000000 101025998805 ⟨17,42,29,1,2,88234⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101025998805,88234,159,2689694,475600⟩) Kq
theorem nll9:Vault19.Window 3 22 17 103314000000000000 0 2903890 3654546 0 0 ⟨10000,55470488684,15817,51138490960,0,0⟩:=
 Vault19.buy nbK2 ⟨⟨754248,295011,1137241,607027,2488,0,⟨13123497816952455984107,148713987565953089768,0⟩⟩,⟨43148253447088082888443730,1230599883,[(167172,294869684),(334345,495846734),(543311,801885106)]⟩⟩ Kq
theorem nlm0:Vault19.Window 3 22 17 103314000000000000 0 3654547 4027861 0 0 ⟨10000,55470488684,15817,51138490960,0,0⟩:=
 Vault19.buy nbK2 ⟨⟨754248,305309,1137241,618523,2763,0,⟨14664013181249208634476,145638983558782899968,0⟩⟩,⟨40605360926167597400571659,1233954006,[(108130,241876043),(189227,308071353),(270325,389305332),(378455,542729731),(486586,696274004),(621748,888271622)]⟩⟩ Kq
theorem nlm1:Vault19.Window 3 22 17 103314000000000000 0 4027862 4214519 0 0 ⟨10000,55470488684,15817,51138490960,0,0⟩:=
 Vault19.buy nbK2 ⟨⟨754248,305309,1098882,624130,2900,0,⟨15011595631412876196292,137630504919629723876,0⟩⟩,⟨37856909826427684953016806,1214995650,(Aster71.Swell.naa6 8 72086 213036389 48733902 54065 975681 72088 3708045747496 0x415c8c0e362654d10521588fba217b9b4af69d94eb073537709c83f72917b75e52d6f4411239916a097e)⟩⟩ Kq
theorem nlm2:Vault19.Window 3 22 17 103314000000000000 0 4214520 4401176 0 0 ⟨10000,55470488684,15817,51138490960,0,0⟩:=
 Vault19.buy nbK2 ⟨⟨754248,305309,1098882,627167,2900,0,⟨15264193265146583643453,135475370229842765545,0⟩⟩,⟨35488187082309785844106780,1214995650,(Aster71.Swell.naa6 27 30894 198358586 7796749 20596 0 46342 1001949120894 0x14d45682c03e0cfd67f374db176fdbbc2df7ad17c7a6ed04bf5a6ff05aa979197694abc2c17b46a76a6e67dcf6d85ecf51a318a30944ead9d599564b4c6142569d511569099803fda4d653c9722c8abb3717734da58095ba1a4bbf7791045330e619aac141ebeb77784b778adb86fb38b8c70af0f2e58ed5600f82591209892c7eeb57f90f112d)⟩⟩ Kq
theorem nAn6:Vault19.Window 3 22 17 103314000000000000 0 2903890 4401176 0 0 ⟨10000,55470488684,15817,51138490960,0,0⟩:=
 (Vault19.Window.joinL nll9 (Vault19.Window.joinL nlm0 (Vault19.Window.joinL nlm1 nlm2)))
theorem nq84:Broad19.Jet.Tariff.Valid 22 6 ⟨16,2138,4564,458,0,794,0,15817,2185894064⟩:=
 ⟨nq7U,by decide,by decide,by decide⟩
theorem nB7A:Track19 3 22 17 103314000000000000 2903890 4401176 ⟨16,2138,4564,458,0,794,0,15817,2185894064⟩:=
 beginAll (n:=7) nq84 Kq nAn6
theorem now6:Vault19.Low 3 22 17 103314000000000000 2903890 4401176:=
 nB7A.done (by decide) Kq
theorem ns7y:Vault19.Item 3 22 17 103314 4401176:=
 Vault19.conclude (by decide) (by decide) (by decide) now6
theorem nl7M:SlideBounds19.ResidualFrom 3 22 17 103314 4401176:=
 ns7y.discharge (by decide)
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq71:Hexa18.Net 132178 18 3045 3824 856 0 473 0 15153 2134651439:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:11+1≤ i
 · exact Hexa18.Shift19.pitch (t:=11) (by decide+kernel) hi hz
 have hl:i≤11:=by omega
 interval_cases i
 · exact⟨4847,0,10306,1,by decide+kernel⟩
 · exact⟨1329,1912,17342,1,by decide+kernel⟩
 · exact⟨14541,10612,182754,9,by decide+kernel⟩
 · exact⟨4694,459,72601,3,by decide+kernel⟩
 · exact⟨29694,6071,607344,22,by decide+kernel⟩
 · exact⟨1250,0,30385,1,by decide+kernel⟩
 · exact⟨5153,0,179350,5,by decide+kernel⟩
 · exact⟨15153,0,622488,16,by decide+kernel⟩
 · exact⟨2500,0,130364,3,by decide+kernel⟩
 · exact⟨5153,0,339560,7,by decide+kernel⟩
theorem nq72:Hexa18.Net 132178 18 3093 4195 1161 0 130 0 15486 2160401910:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:11+1≤ i
 · exact Hexa18.Shift19.pitch (t:=11) (by decide+kernel) hi hz
 have hl:i≤11:=by omega
 interval_cases i
 · exact⟨4514,0,10972,1,by decide+kernel⟩
 · exact⟨2582,4195,34836,2,by decide+kernel⟩
 · exact⟨13542,11944,188748,9,by decide+kernel⟩
 · exact⟨4028,1458,78262,3,by decide+kernel⟩
 · exact⟨14514,4201,311664,11,by decide+kernel⟩
 · exact⟨1250,0,31013,1,by decide+kernel⟩
 · exact⟨5486,0,174165,5,by decide+kernel⟩
 · exact⟨7743,0,312272,8,by decide+kernel⟩
 · exact⟨2500,0,133247,3,by decide+kernel⟩
 · exact⟨7743,0,475513,10,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem na6U:Slide19.Info 2 1 14 23 14 98574000000000000 97303420980 ⟨14,44,23,1,2,88275⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨97303420980,88275,220,3714339,377200⟩) Kq
theorem nln4:Vault19.Window 3 23 14 98574000000000000 0 3035885 3765977 0 0 ⟨10000,53169073918,15153,52017714463,0,0⟩:=
 Vault19.buy na6U ⟨⟨858947,336077,1178375,697478,3075,0,⟨18878856245480468396319,266387765808098976079,0⟩⟩,⟨38545312022239011777288743,1016497269,(Aster71.Swell.naa6 15 45241 175935551 17581926 30160 0 45243 882938997369 0x9884c824acf09f8957a2dc7678a1fea77ad7c017802bcf2bd91431002bf000af4643f3946fc33439a2cef2d16266fc9320d92cd77dcd42c27d7f59cbdce1a493051f3033aa1c66f4ac940)⟩⟩ Kq
theorem nln5:Vault19.Window 3 23 14 98574000000000000 0 3765978 3947448 0 0 ⟨10000,53169073918,15153,52017714463,0,0⟩:=
 Vault19.buy na6U ⟨⟨791656,324741,1022977,647846,2928,0,⟨15050663285946717592094,215909293238605812442,0⟩⟩,⟨30017621898499887865656116,981213935,(Aster71.Swell.naa6 32 27061 154709113 6762095 13530 2098103 36084 496570687680 0x9dde621df3f8ca930f1a73386cb6d597e90e278928cfd171bd28db537f7b641e5da1b0dce47a02ee3ad968af048b4c81ac7c3cf9456a991857a68d90e50fb4fe8d710f494971d8744ec7211b99d452dac3a1c9dddfc0a6a6d8e15040f960b0271fb8c721c2d137d19d29904b17ceab176e7ac365be8b726d9bb198f9e043de579f1b59d6a0afc4e90f1c7edf2fabbce92b3c24a0b450816e5a347ea)⟩⟩ Kq
theorem nln6:Vault19.Window 3 23 14 98574000000000000 0 3947449 4038184 0 0 ⟨10000,53169073918,15153,52017714463,0,0⟩:=
 Vault19.buy na6U ⟨⟨791656,331202,1086847,667321,3713,0,⟨16980759594112850367930,171122893081864826640,0⟩⟩,⟨31887816477965020627497443,965481016,(Aster71.Swell.naa6 18 44584 163760305 11987567 29723 0 37155 688988869890 0xe8b6d10453406c7c73d96dc223e52d2eb78901eedfd5019c55fe61e453e1301471feadcc053754efb0e1a94a08fe585733f443e1031fe8d27102fa6f25a2649261f1c31a84795ff080870fb9bf167d0e01c1d0d40254883eb)⟩⟩ Kq
theorem nln7:Vault19.Window 3 23 14 98574000000000000 0 4038185 4128919 0 0 ⟨10000,53169073918,15153,52017714463,0,0⟩:=
 Vault19.buy na6U ⟨⟨791656,335635,1095074,677829,4081,0,⟨18083899325316939038326,154150478188577502994,0⟩⟩,⟨32626963380184767720835617,967489611,(Aster71.Swell.naa6 21 37651 162992531 10759031 22590 0 45183 839704999722 0xe4016084b07a704ac699f29e0c91000fe0452c1db7a33398acaa2f860a36cb09f5627985d9b97ee629aa53194aabc47a211bab45e311cc667be300e37d490e7b2d721bdae7485d4317beb83b520fa07696b8d8ce7ba0f70af7caad9c6f6a960a836cb629e4e9edf9)⟩⟩ Kq
theorem nln8:Vault19.Window 3 23 14 98574000000000000 0 4128920 4219655 0 0 ⟨10000,53169073918,15153,52017714463,0,0⟩:=
 Vault19.buy na6U ⟨⟨791656,340459,1088179,698259,4848,0,⟨20172779258589419729665,99687820898553138739,0⟩⟩,⟨33702856956336361981636869,963692941,(Aster71.Swell.naa6 17 45831 165469467 12538190 30554 0 45832 848645432248 0x32278b2c919fcb1919c9dd78e814de21c23a895944768cbf62d6e5333f0f1220547d01031fb41a31d3d7b73a0ebcff9c389dca1642c05a5e5ac132d644ff7eff17dd16a0a2f17d366dbfcf450f2e2acf7de21a680)⟩⟩ Kq
theorem nln9:Vault19.Window 3 23 14 98574000000000000 0 4219656 4310390 0 0 ⟨10000,53169073918,15153,52017714463,0,0⟩:=
 Vault19.buy na6U ⟨⟨791656,345016,1088179,724601,5825,0,⟨22638792592204346592625,31868180631460122290,0⟩⟩,⟨34921133004408694987737690,961165388,(Aster71.Swell.naa6 14 46444 166262430 16891753 30963 963035 54186 1553424676122 0x7e4284a72f416b6fe4ab7276dc47d3d37f0924d394422673cfdbfd30a6c81e218b8db7567403d5bf99ad610cd956775ee9dc4b62b6dd45eaf05f636c9e0a71a001349556f7d5b7)⟩⟩ Kq
theorem nlo0:Vault19.Window 3 23 14 98574000000000000 0 4310391 4401126 0 0 ⟨10000,53169073918,15153,52017714463,0,0⟩:=
 Vault19.buy na6U ⟨⟨791656,347232,1079167,734875,6118,0,⟨23881282704735789540095,3494521607137251771,0⟩⟩,⟨36358126643038954887845414,963862094,(Aster71.Swell.naa6 9 67517 174015906 33411146 56264 0 45013 1204425759731 0x24561e1e2419ee98d41539768089c26b4795adada5b167e26c02de05a564e6f878d7e9eca2dc98a50b401474d35)⟩⟩ Kq
theorem nlo1:Vault19.Window 3 23 14 98574000000000000 0 4401127 4491861 0 0 ⟨10000,53169073918,15153,52017714463,0,0⟩:=
 Vault19.buy na6U ⟨⟨764953,342584,1064527,716296,6037,0,⟨22026991866507710407890,0,0⟩⟩,⟨34372928234697225954086016,950362976,[(66613,171122174),(133227,212349074),(199840,268226246),(266454,332063057),(333067,400830714),(416334,495326126),(499601,594241231),(616174,732728732)]⟩⟩ Kq
theorem nAp1:Vault19.Window 3 23 14 98574000000000000 0 3035885 4491861 0 0 ⟨10000,53169073918,15153,52017714463,0,0⟩:=
 (Vault19.Window.joinL nln4 (Vault19.Window.joinL nln5 (Vault19.Window.joinL nln6 (Vault19.Window.joinL nln7 (Vault19.Window.joinL nln8 (Vault19.Window.joinL nln9 (Vault19.Window.joinL nlo0 nlo1)))))))
theorem nq9b:Broad19.Jet.Tariff.Valid 23 5 ⟨18,3045,3824,856,0,473,0,15153,2134651439⟩:=
 ⟨nq71,by decide,by decide,by decide⟩
theorem nB7H:Track19 3 23 14 98574000000000000 3035885 4491861 ⟨18,3045,3824,856,0,473,0,15153,2134651439⟩:=
 beginAll (n:=6) nq9b Kq nAp1
theorem nm2d:Slide19.Info 2 1 14 23 14 98574000000000000 97303420980 ⟨14,44,23,1,2,88275⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨97303420980,88275,220,3714339,377200⟩) Kq
theorem nlo2:Vault19.Window 3 23 14 98574000000000000 1 3035885 4491861 132178 164302 ⟨10000,54607933508,15486,52455472470,2134651439,15153⟩:=
 Vault19.buy nm2d ⟨⟨511000,226754,1936602,602181,4119,32,⟨7173278026209114205961,5850364870662003123,3209614616850184451156⟩⟩,⟨12101899478935663075569136,628873657,[(264546,347227692)]⟩⟩ Kq
theorem nAp2:Vault19.Window 3 23 14 98574000000000000 1 3035885 4491861 132178 164302 ⟨10000,54607933508,15486,52455472470,2134651439,15153⟩:=
 nlo2
theorem nq9c:Broad19.Jet.Tariff.Valid 23 5 ⟨18,3093,4195,1161,0,130,0,15486,2160401910⟩:=
 ⟨nq72,by decide,by decide,by decide⟩
theorem nB7I:Track19 3 23 14 98574000000000000 3035885 4491861 ⟨18,3093,4195,1161,0,130,0,15486,2160401910⟩:=
 nB7H.next (m:=164302) (n:=6) Kq nq9c Kq nAp2
theorem nox0:Vault19.Low 3 23 14 98574000000000000 3035885 4491861:=
 nB7I.done (by decide) Kq
theorem ns7D:Vault19.Item 3 23 14 98574 4491861:=
 Vault19.conclude (by decide) (by decide) (by decide) nox0
theorem nl7S:SlideBounds19.ResidualFrom 3 23 14 98574 4491861:=
 ns7D.discharge (by decide)
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq73:Hexa18.Net 132178 18 3373 3930 1257 0 61 0 15248 2141993033:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:10+1≤ i
 · exact Hexa18.Shift19.pitch (t:=10) (by decide+kernel) hi hz
 have hl:i≤10:=by omega
 interval_cases i
 · exact⟨4752,0,10496,1,by decide+kernel⟩
 · exact⟨1318,1965,17364,1,by decide+kernel⟩
 · exact⟨4752,3664,61488,3,by decide+kernel⟩
 · exact⟨4504,744,74216,3,by decide+kernel⟩
 · exact⟨14752,3368,305952,11,by decide+kernel⟩
 · exact⟨1250,0,30564,1,by decide+kernel⟩
 · exact⟨5248,0,177870,5,by decide+kernel⟩
 · exact⟨953,0,38942,1,by decide+kernel⟩
 · exact⟨2500,0,131186,3,by decide+kernel⟩
theorem nq74:Hexa18.Net 132178 18 3482 4452 1033 0 0 0 15486 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:9+1≤ i
 · exact Hexa18.Shift19.pitch (t:=9) (by decide+kernel) hi hz
 have hl:i≤9:=by omega
 interval_cases i
 · exact⟨4515,0,10970,1,by decide+kernel⟩
 · exact⟨1033,2226,17934,1,by decide+kernel⟩
 · exact⟨4515,3980,62910,3,by decide+kernel⟩
 · exact⟨4030,1455,78245,3,by decide+kernel⟩
 · exact⟨14517,4196,311614,11,by decide+kernel⟩
 · exact⟨1250,0,30970,1,by decide+kernel⟩
 · exact⟨1033,64,36178,1,by decide+kernel⟩
 · exact⟨7743,0,310184,8,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem na6V:Slide19.Info 2 1 15 23 15 100777000000000000 99225174597 ⟨15,44,25,1,2,88263⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨99225174597,88263,202,3417192,410000⟩) Kq
theorem nlo3:Vault19.Window 3 23 15 100777000000000000 0 3035885 3791424 0 0 ⟨10000,53234011872,15248,51663074594,0,0⟩:=
 Vault19.buy na6V ⟨⟨729637,289111,1137241,600201,2925,0,⟨11074132278605137067756,122540336856625154751,0⟩⟩,⟨24229702666900013533098833,944574588,(Aster71.Swell.naa6 14 50192 175790802 20872637 30115 2692498 40156 648554054628 0x278861798af62ea576c4ab85e16ef7d7d99cb579d773ee98d77673a46cef87d28af274a4a820a6ab410243b9536c165db3ab60e78eeed87ba1a2d2f8c9f79ea4204c2de7b0)⟩⟩ Kq
theorem nlo4:Vault19.Window 3 23 15 100777000000000000 0 3791425 3979257 0 0 ⟨10000,53234011872,15248,51663074594,0,0⟩:=
 Vault19.buy na6V ⟨⟨729637,295348,887656,598270,2727,0,⟨11390120106425699812023,140783052276624660631,0⟩⟩,⟨23380500316639338613916288,981072001,(Aster71.Swell.naa6 26 30765 150142050 7637792 17580 0 39556 691611897944 0x61b64ae491ca5e650701b7b4acf87c8e14c31ca64652ecf3c217e7e323f3a0e42b651c8908ba4c3d7652fcde48cb4a67b856e15d8674ad1a2b068768ae94faae2e760e0b4b3caa3e11e4e11f73d81d2912a8e2fc059049e7e463f597f55d70949c8a9335e3228fefcd30f68feaa8c6dbfdde54f0d50e4a1a5fab203185793b2b)⟩⟩ Kq
theorem nlo5:Vault19.Window 3 23 15 100777000000000000 0 3979258 4073174 0 0 ⟨10000,53234011872,15248,51663074594,0,0⟩:=
 Vault19.buy na6V ⟨⟨729637,301223,869511,615628,3416,0,⟨12784070439445817382435,109024233636571998655,0⟩⟩,⟨23762069778497447383945111,960550952,(Aster71.Swell.naa6 22 31377 148161906 8950450 17930 1992863 44825 857044407450 0x110ff136206310a42f8e31cc1799d865d3e3be2b9cd9d3b18ad0f8aad35e5a4e087e9feaf620f5fcbc2d3d0b141396ede94ab5cd6f397587e82c7f0dede2d5e67e3cb34fadd9e285c879eabe255fbf2175407fd0f64e5e645a12b586e68c579b2ffe74efc0efee8a6a2937810a8)⟩⟩ Kq
theorem nlo6:Vault19.Window 3 23 15 100777000000000000 0 4073175 4167090 0 0 ⟨10000,53234011872,15248,51663074594,0,0⟩:=
 Vault19.buy na6V ⟨⟨729637,305255,875775,625439,3755,0,⟨13708364089545078467206,91673841271342352271,0⟩⟩,⟨24107643643579141891741032,960370163,(Aster71.Swell.naa6 33 27254 148325926 4865742 13627 1995366 36341 487431693861 0x26a041b03a4c55351b812fc453b502a64f6ea05ad33220c3f39c18ad065fc23f46d472a6d21200f0b41399c2c36788b5e5b1c318d8b3a83294c7de7279610aabc980af358a39c3f47d404446b5c29a782dbe3db4a957065bc5d5ad3a3b9552860e3e6c2c3c148f4561006681ccfff5cdbd22f43a1bee56642c526f4917b2820f87d52f6cf5c5974ede209bb5d2fbcdc450d60c5614e3a61c4403022f9c262a32f)⟩⟩ Kq
theorem nlo7:Vault19.Window 3 23 15 100777000000000000 0 4167091 4261007 0 0 ⟨10000,53234011872,15248,51663074594,0,0⟩:=
 Vault19.buy na6V ⟨⟨729637,305658,881149,641647,4344,0,⟨14678208238728710412897,58132814162375031124,0⟩⟩,⟨23978753334061748720102887,943211640,(Aster71.Swell.naa6 31 27290 148835385 6460645 13645 1941322 40937 768146698566 0xf90df7628eb5fcdd4fb248ddb486e8484f7562c10ce2353e5a4ff4a55c67ce2a74d9e77b967e27f13ba817ac7b65156333e561e30e294897d269efba2cc9d87d30b3ea39cd570157918c62398b3ef778ba7b2a349a0327b429dbbca64956dae20c9c6170fdec105c73e7a5b72a89a858d856882eb40358331c6ed753a0b4be5c09fddae7491ffdea1bf95a528f18cfe2f81b26da21992432d6)⟩⟩ Kq
theorem nlo8:Vault19.Window 3 23 15 100777000000000000 0 4261008 4354923 0 0 ⟨10000,53234011872,15248,51663074594,0,0⟩:=
 Vault19.buy na6V ⟨⟨729637,309749,875775,667314,5291,0,⟨16671496946841752814210,518543931658132106,0⟩⟩,⟨24692840586124732808644898,936347298,(Aster71.Swell.naa6 23 32265 149996374 9353100 18437 1258495 46095 828079988610 0x60811893f4b780528dd27d9b2b615360b23ccb8e5a8a37ef556ce734ff8ca55dc4a8a0327a6d1467a042e062082ab42fc801d56f7a4772d0e5bd94a073998a3e540148adf9a02c94a0a6d1d2acb61221f548c2512d02adc46b296395c76c9cf6557b9715be878ace467cc1588368609b42dc)⟩⟩ Kq
theorem nlo9:Vault19.Window 3 23 15 100777000000000000 0 4354924 4448839 0 0 ⟨10000,53234011872,15248,51663074594,0,0⟩:=
 Vault19.buy na6V ⟨⟨729637,311739,869511,670783,5318,0,⟨17048869378485329532317,1018221063399907329,0⟩⟩,⟨25495860095318184005723518,942226027,(Aster71.Swell.naa6 15 44962 153344813 17123417 29975 0 52457 1424611678728 0x30b0efc03f6a76e0357ddd7a6d1a9f60f6a9f71613b5a8b1299bf87bdecddaaf4905dfb05506d7493737cb651221de56cc4dcee75b7152000b90d5f476d0b73bb05f2982e45db8f20dcce26d)⟩⟩ Kq
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nlp0:Vault19.Window 3 23 15 100777000000000000 0 4448840 4542755 0 0 ⟨10000,53234011872,15248,51663074594,0,0⟩:=
 Vault19.buy na6V ⟨⟨705026,307566,846234,651012,5144,0,⟨15665036941270567271027,550993684701768339,0⟩⟩,⟨23946282927692320944850586,930602346,[(53396,153097099),(96114,175897176),(138831,207315218),(181549,244054571),(224266,284762379),(266984,328108232),(309701,375359548),(352419,427001460),(405816,491558292),(459213,556118850),(533968,646506741),(619403,749811825)]⟩⟩ Kq
theorem nAp3:Vault19.Window 3 23 15 100777000000000000 0 3035885 4542755 0 0 ⟨10000,53234011872,15248,51663074594,0,0⟩:=
 (Vault19.Window.joinL nlo3 (Vault19.Window.joinL nlo4 (Vault19.Window.joinL nlo5 (Vault19.Window.joinL nlo6 (Vault19.Window.joinL nlo7 (Vault19.Window.joinL nlo8 (Vault19.Window.joinL nlo9 nlp0)))))))
theorem nq9d:Broad19.Jet.Tariff.Valid 23 5 ⟨18,3373,3930,1257,0,61,0,15248,2141993033⟩:=
 ⟨nq73,by decide,by decide,by decide⟩
theorem nB7J:Track19 3 23 15 100777000000000000 3035885 4542755 ⟨18,3373,3930,1257,0,61,0,15248,2141993033⟩:=
 beginAll (n:=5) nq9d Kq nAp3
theorem nm2e:Slide19.Info 2 1 15 23 15 100777000000000000 99225174597 ⟨15,44,25,1,2,88263⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨99225174597,88263,202,3417192,410000⟩) Kq
theorem nlp1:Vault19.Window 3 23 15 100777000000000000 1 3035885 4542755 132178 163621 ⟨10000,57956298820,15486,55682320000,2141993033,15248⟩:=
 Vault19.buy nm2e ⟨⟨524679,223581,1936602,605375,3916,33,⟨7546089867599339364468,5250184284026638090,3305273086381574911561⟩⟩,⟨13660197324883717636358607,675315819,[(279476,373540580)]⟩⟩ Kq
theorem nAp4:Vault19.Window 3 23 15 100777000000000000 1 3035885 4542755 132178 163621 ⟨10000,57956298820,15486,55682320000,2141993033,15248⟩:=
 nlp1
theorem nq9e:Broad19.Jet.Tariff.Valid 23 5 ⟨18,3482,4452,1033,0,0,0,15486,2160360000⟩:=
 ⟨nq74,by decide,by decide,by decide⟩
theorem nB7K:Track19 3 23 15 100777000000000000 3035885 4542755 ⟨18,3482,4452,1033,0,0,0,15486,2160360000⟩:=
 nB7J.next (m:=163621) (n:=13) Kq nq9e Kq nAp4
theorem nox1:Vault19.Low 3 23 15 100777000000000000 3035885 4542755:=
 nB7K.done (by decide) Kq
theorem ns7E:Vault19.Item 3 23 15 100777 4542755:=
 Vault19.conclude (by decide) (by decide) (by decide) nox1
theorem nl7T:SlideBounds19.ResidualFrom 3 23 15 100777 4542755:=
 ns7E.discharge (by decide)
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq8a:Hexa18.Net 132178 18 2326 4195 391 0 899 0 15486 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:15+1≤ i
 · exact Hexa18.Shift19.pitch (t:=15) (by decide+kernel) hi hz
 have hl:i≤15:=by omega
 interval_cases i
 · exact⟨4515,0,10970,1,by decide+kernel⟩
 · exact⟨2580,4195,34840,2,by decide+kernel⟩
 · exact⟨4515,3980,62910,3,by decide+kernel⟩
 · exact⟨4030,1455,78245,3,by decide+kernel⟩
 · exact⟨14517,4196,311614,11,by decide+kernel⟩
 · exact⟨1250,0,31010,1,by decide+kernel⟩
 · exact⟨1097,0,34835,1,by decide+kernel⟩
 · exact⟨7743,0,312240,8,by decide+kernel⟩
 · exact⟨2500,0,133432,3,by decide+kernel⟩
 · exact⟨7743,0,476710,10,by decide+kernel⟩
 · exact⟨7743,0,572437,11,by decide+kernel⟩
 · exact⟨625,0,57879,1,by decide+kernel⟩
 · exact⟨7743,0,788425,13,by decide+kernel⟩
 · exact⟨7743,0,908665,14,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem na8s:Slide19.Info 2 1 16 24 16 102563000000000000 100581232339 ⟨16,46,27,1,2,88264⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨100581232339,88264,204,3451709,442800⟩) Kq
theorem nlr1:Vault19.Window 3 24 16 102563000000000000 0 3167880 3906882 0 0 ⟨10000,58326796448,15486,55537280000,0,0⟩:=
 Vault19.buy na8s ⟨⟨791656,318138,1137241,653414,3159,0,⟨16875501164073094729912,166176123739348621533,0⟩⟩,⟨41044398556398024338506015,1158126958,(Aster71.Swell.naa6 8 70697 209820355 46324237 53023 0 53024 1283211500896 0x36c3b7d11dbd09ca9aecd3d19a8d47121e9936faf91fe02b177d51186d00c12298eabb0ead380c02a)⟩⟩ Kq
theorem nlr2:Vault19.Window 3 24 16 102563000000000000 0 3906883 4090535 0 0 ⟨10000,58326796448,15486,55537280000,0,0⟩:=
 Vault19.buy na8s ⟨⟨739403,295348,970378,612528,2959,0,⟨12904263877095225579510,120756653274156225100,0⟩⟩,⟨29118727176651516450490701,1073174725,(Aster71.Swell.naa6 11 54694 181168324 24098918 43755 0 43756 650734156304 0xcc7da548aaa284f90ad14cc170c335f8d7043f006785b9ec65bd1623ebea512250452a97eb410299ff0917a77043747919c013513e00)⟩⟩ Kq
theorem nlr3:Vault19.Window 3 24 16 102563000000000000 0 4090536 4274187 0 0 ⟨10000,58326796448,15486,55537280000,0,0⟩:=
 Vault19.buy na8s ⟨⟨729637,295348,970378,608398,2959,0,⟨12767815145188497565694,116091274537355037184,0⟩⟩,⟨27127368164272682569292892,1071538370,(Aster71.Swell.naa6 49 21535 171353607 3221239 9229 1801139 33843 484712813985 0x448732602a0b7ec601d12bc561194b5c03f5e4040c0c98ca2a5a753b0352c94a5a2622b409be20b5b9374ab414c6c243fd1fda96e69bd3e2eed2b40f24b0c7361b204e6a473dc032f4736d33c64626190a807b84e79cdce089ccc5050bd1038d030a435e5d38b833175005e263756d0e22f71bea8818221cae35b62f17028a56d387b0d8695c62430256844c192d0322c0a1211582286d0223542f616459abe88e5cfca6820d2eabc7127410103d24959d8c399a019e25ddd65fb9b372de868041739c91caba10e96fdb0b3bfc0b5f45670663b0d6790e3ce5c460601c9e5059b85ed641917c0df2f56f4c93f940)⟩⟩ Kq
theorem nlr4:Vault19.Window 3 24 16 102563000000000000 0 4274188 4366014 0 0 ⟨10000,58326796448,15486,55537280000,0,0⟩:=
 Vault19.buy na8s ⟨⟨754248,311739,985610,644634,3632,0,⟨16199281706936054573676,101543912413324726838,0⟩⟩,⟨31828053480501955002157834,1090460210,(Aster71.Swell.naa6 30 29689 174873988 6651242 14844 2724750 44536 986681451984 0x9f19f73507dfb573601643a2e6f0f6f40fe0d1645906aa2fcce69e535344a54c914f3bf1c3bf62c4392be4f1259e34aaf19dbb517b4baecaebb71f393634f38b1103b4a9c89fc5ab4730cb22741142f8ed084519bb9238b0efe50db4e1cecb51092bbcad5362985155493816e585e978010eb96dc8aa43003a6bc4ff7568b02565c54d0a0f4fe7353b373f9c090926ff0e43b2e2a49)⟩⟩ Kq
theorem nlr5:Vault19.Window 3 24 16 102563000000000000 0 4366015 4457840 0 0 ⟨10000,58326796448,15486,55537280000,0,0⟩:=
 Vault19.buy na8s ⟨⟨744152,311739,965463,649593,4048,0,⟨16568045665806519233842,71949101159402869473,0⟩⟩,⟨30419999341583008128036413,1067356254,(Aster71.Swell.naa6 41 25978 171940032 4335130 12989 356981 35721 458675143290 0x1381e79b03a34d7b7f7c4ee3d05a56456e49c964ff5b3bd3306b8c5ce04f9c96b970c24e5e8b75d5c81402863580d511911ef16b5dbddf91c151461074615786a420cd44126a951747e5ce38b18aaa64d0583108d227120c8b89a8fd4396056c40bbe9a1a4933491e94d12a5a0f00c4bae9c882d641c0303371ccd5a64ee411c3b8a85960a7154338beadee49c287d54360ee0c99e5ead953beb5a6a72457cb799c43800f44cc29e3c3337afabd4ed00fff50381f1c950cf9190f541aa5bb15bc5fe10cca6fc9d)⟩⟩ Kq
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nlr6:Vault19.Window 3 24 16 102563000000000000 0 4457841 4549666 0 0 ⟨10000,58326796448,15486,55537280000,0,0⟩:=
 Vault19.buy na8s ⟨⟨764344,320197,971562,691837,5030,0,⟨20342596831550920243418,12181145941703091432,0⟩⟩,⟨33111119944152661618400539,1064865105,(Aster71.Swell.naa6 35 30018 175360111 4941573 13341 2024642 40027 579841288858 0xce8cdc2868f21b7fc598df4fea5728e930d922f6e5ef4c8f94ebd0d5451560da879421b2ab6e118d4fca1e4628d4b42473fd93c8dc40f57c9881f5c4b4d751d74bdf92d7b0dcacf3e6af0e8e302c223a45b97e0dd0857cd444a3acddcc40025067dd215db22abfbab794e1ae4718b28b04d95fce685680c96a33c0e422bf55d881d4c3fead86cf42a1f4917d96d7fdea5d73883592dcca71bb15fa1aabc7410e6bdff907b67e29d0fd64e3)⟩⟩ (by decide+kernel)
theorem nlr7:Vault19.Window 3 24 16 102563000000000000 0 4549667 4641492 0 0 ⟨10000,58326796448,15486,55537280000,0,0⟩:=
 Vault19.buy na8s ⟨⟨754248,320197,958558,690582,5166,0,⟨20264521535288955824730,1541374473040410690,0⟩⟩,⟨32828787975205536575732845,1060294679,(Aster71.Swell.naa6 22 35577 174833054 9697391 20330 2501181 50826 1088158738740 0xcbbd168dbeaef2225e437d3e942419949eeec923ba9df42729f6d3f9a453f4d79f890bc50de46be61887855d3ffee6b8a91d9d5e2661e7643119c7f5d31832319575433a535b1bc402f51de5b4e43dd331259b4741b2ea1c987c9f4df64809f19fe193dc441d5d73ef6bd2dfb0c7)⟩⟩ (by decide+kernel)
theorem nAr1:Vault19.Window 3 24 16 102563000000000000 0 3167880 4641492 0 0 ⟨10000,58326796448,15486,55537280000,0,0⟩:=
 (Vault19.Window.joinL nlr1 (Vault19.Window.joinL nlr2 (Vault19.Window.joinL nlr3 (Vault19.Window.joinL nlr4 (Vault19.Window.joinL nlr5 (Vault19.Window.joinL nlr6 nlr7))))))
theorem nq9m:Broad19.Jet.Tariff.Valid 24 6 ⟨18,2326,4195,391,0,899,0,15486,2160360000⟩:=
 ⟨nq8a,by decide,by decide,by decide⟩
theorem nB7S:Track19 3 24 16 102563000000000000 3167880 4641492 ⟨18,2326,4195,391,0,899,0,15486,2160360000⟩:=
 beginAll (n:=8) nq9m (by decide+kernel) nAr1
theorem nox6:Vault19.Low 3 24 16 102563000000000000 3167880 4641492:=
 nB7S.done (by decide) (by decide+kernel)
theorem ns7O:Vault19.Item 3 24 16 102563 4641492:=
 Vault19.conclude (by decide) (by decide) (by decide) nox6
theorem nl73:SlideBounds19.ResidualFrom 3 24 16 102563 4641492:=
 ns7O.discharge (by decide)
end Aster71.Contact.Joint19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option maxRecDepth 64000
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq78:Hexa18.Net 132178 19 3107 3401 0 0 1164 0 14565 2093401227:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:12+1≤ i
 · exact Hexa18.Shift19.pitch (t:=12) (by decide+kernel) hi hz
 have hl:i≤12:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1261,1652,17478,1,by decide+kernel⟩
 · exact⟨16305,8260,172170,9,by decide+kernel⟩
 · exact⟨5000,0,68695,3,by decide+kernel⟩
 · exact⟨30870,1955,579120,22,by decide+kernel⟩
 · exact⟨4855,0,120000,4,by decide+kernel⟩
 · exact⟨1000,0,35458,1,by decide+kernel⟩
 · exact⟨14565,0,619203,16,by decide+kernel⟩
 · exact⟨4855,0,258823,6,by decide+kernel⟩
 · exact⟨5000,0,337161,7,by decide+kernel⟩
 · exact⟨14565,0,1136651,22,by decide+kernel⟩
theorem nq79:Hexa18.Net 132178 19 3482 4865 207 0 413 0 15486 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:8+1≤ i
 · exact Hexa18.Shift19.pitch (t:=8) (by decide+kernel) hi hz
 have hl:i≤8:=by omega
 interval_cases i
 · exact⟨4515,0,10970,1,by decide+kernel⟩
 · exact⟨709,2388,18582,1,by decide+kernel⟩
 · exact⟨4515,3980,62910,3,by decide+kernel⟩
 · exact⟨4030,1455,78245,3,by decide+kernel⟩
 · exact⟨14517,4196,311614,11,by decide+kernel⟩
 · exact⟨1250,0,30970,1,by decide+kernel⟩
 · exact⟨1709,485,80924,2,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nc84:Slide19.Info 2 1 15 24 15 101443000000000000 99795409776 ⟨15,46,25,1,2,88275⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨99795409776,88275,221,3727846,410000⟩) Kq
theorem nlq8:Vault19.Window 3 24 15 101443000000000000 0 3167880 3895955 0 0 ⟨10000,56411766896,14565,57106133497,0,0⟩:=
 Vault19.buy nc84 ⟨⟨729637,285386,1137241,590772,2421,0,⟨10323425507159053056733,145005896673674125015,0⟩⟩,⟨26107221052850376977038506,979996949,[(74319,199211692),(133774,241949853),(193230,295905455),(267549,370238182),(327004,451013649),(386460,532363531),(460779,634075789),(564826,776501332)]⟩⟩ Kq
theorem nlq9:Vault19.Window 3 24 15 101443000000000000 0 3895956 4619639 0 0 ⟨10000,56411766896,14565,57106133497,0,0⟩:=
 Vault19.buy nc84 ⟨⟨754248,315608,1137241,606972,1973,0,⟨12880407750018567276251,237998397342841500742,0⟩⟩,⟨35735219306029648367828655,1190798439,(Aster71.Swell.naa6 31 28179 206667105 7219870 14089 3246529 37574 652484909420 0x194fec4b901a0189d6c12d7a648334eafb18c686ac4f2bb3080c2e382929c479ddb3285cf849acc9c22451f37b080e12a34a8bdcbded718a54adffcc0d853c10b7d759110531a518767802168056673600241086bb84e1f460744fab254eee621edae87106337e075e51b12a8cdfa79a0003bf8f4714c48b6e6c895d2116e0368a8a29f2427a3a02f598429b6eab5b2312755fbc1517fc774)⟩⟩ Kq
theorem nAq9:Vault19.Window 3 24 15 101443000000000000 0 3167880 4619639 0 0 ⟨10000,56411766896,14565,57106133497,0,0⟩:=
 (Vault19.Window.joinL nlq8 nlq9)
theorem nq9k:Broad19.Jet.Tariff.Valid 24 5 ⟨19,3107,3401,0,0,1164,0,14565,2093401227⟩:=
 ⟨nq78,by decide,by decide,by decide⟩
theorem nB7Q:Track19 3 24 15 101443000000000000 3167880 4619639 ⟨19,3107,3401,0,0,1164,0,14565,2093401227⟩:=
 beginAll (n:=13) nq9k Kq nAq9
theorem nm2q:Slide19.Info 2 1 15 24 15 101443000000000000 99795409776 ⟨15,46,25,1,2,88275⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨99795409776,88275,221,3727846,410000⟩) Kq
theorem nlr0:Vault19.Window 3 24 15 101443000000000000 1 3167880 4619639 132178 168431 ⟨10000,60003207328,15486,57842680000,2093401227,14565⟩:=
 Vault19.buy nm2q ⟨⟨729637,309749,1469288,787053,4751,28,⟨24413920909655665839524,53653189907663867548,9006770741635227885234⟩⟩,⟨47857398543698397715582021,951188425,[(387186,482192898)]⟩⟩ Kq
theorem nAr0:Vault19.Window 3 24 15 101443000000000000 1 3167880 4619639 132178 168431 ⟨10000,60003207328,15486,57842680000,2093401227,14565⟩:=
 nlr0
theorem nq9l:Broad19.Jet.Tariff.Valid 24 5 ⟨19,3482,4865,207,0,413,0,15486,2160360000⟩:=
 ⟨nq79,by decide,by decide,by decide⟩
theorem nB7R:Track19 3 24 15 101443000000000000 3167880 4619639 ⟨19,3482,4865,207,0,413,0,15486,2160360000⟩:=
 nB7Q.next (m:=168431) (n:=13) Kq nq9l Kq nAr0
theorem nox5:Vault19.Low 3 24 15 101443000000000000 3167880 4619639:=
 nB7R.done (by decide) Kq
theorem ns7N:Vault19.Item 3 24 15 101443 4619639:=
 Vault19.conclude (by decide) (by decide) (by decide) nox5
theorem nl72:SlideBounds19.ResidualFrom 3 24 15 101443 4619639:=
 ns7N.discharge (by decide)
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq8b:Hexa18.Net 132178 18 3067 3983 986 0 326 0 15296 2145662006:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:11+1≤ i
 · exact Hexa18.Shift19.pitch (t:=11) (by decide+kernel) hi hz
 have hl:i≤11:=by omega
 interval_cases i
 · exact⟨4705,0,10590,1,by decide+kernel⟩
 · exact⟨2624,3983,34752,2,by decide+kernel⟩
 · exact⟨14115,11180,185310,9,by decide+kernel⟩
 · exact⟨1470,295,25005,1,by decide+kernel⟩
 · exact⟨1337,321,27914,1,by decide+kernel⟩
 · exact⟨1250,0,30652,1,by decide+kernel⟩
 · exact⟨1059,0,35427,1,by decide+kernel⟩
 · exact⟨956,0,38957,1,by decide+kernel⟩
 · exact⟨2500,0,131591,3,by decide+kernel⟩
 · exact⟨5295,0,335039,7,by decide+kernel⟩
theorem nq8c:Hexa18.Net 132178 18 3093 4195 1161 0 130 0 15486 2160401910:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:11+1≤ i
 · exact Hexa18.Shift19.pitch (t:=11) (by decide+kernel) hi hz
 have hl:i≤11:=by omega
 interval_cases i
 · exact⟨4514,0,10972,1,by decide+kernel⟩
 · exact⟨2582,4195,34836,2,by decide+kernel⟩
 · exact⟨13542,11944,188748,9,by decide+kernel⟩
 · exact⟨4028,1458,78262,3,by decide+kernel⟩
 · exact⟨14514,4201,311664,11,by decide+kernel⟩
 · exact⟨1250,0,31013,1,by decide+kernel⟩
 · exact⟨5486,0,174165,5,by decide+kernel⟩
 · exact⟨7743,0,312272,8,by decide+kernel⟩
 · exact⟨2500,0,133247,3,by decide+kernel⟩
 · exact⟨7743,0,475513,10,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nbK5:Slide19.Info 2 1 17 24 17 103542000000000000 101121232779 ⟨17,46,29,1,2,88255⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101121232779,88255,190,3213660,475600⟩) Kq
theorem nlr8:Vault19.Window 3 24 17 103542000000000000 0 3167880 3891477 0 0 ⟨10000,59098223616,15296,56729446078,0,0⟩:=
 Vault19.buy nbK5 ⟨⟨754248,295011,1137241,617246,2801,0,⟨13781045313590275547010,128052135013915012847,0⟩⟩,⟨38777681561661643225628371,1212295948,[(104483,246616547),(182845,308258435),(261207,383400514),(365690,533924672),(470173,684596751),(600777,873023978)]⟩⟩ Kq
theorem nlr9:Vault19.Window 3 24 17 103542000000000000 0 3891478 4251080 0 0 ⟨10000,59098223616,15296,56729446078,0,0⟩:=
 Vault19.buy nbK5 ⟨⟨754248,305309,1178375,618728,2628,0,⟨14650248419175670999121,155883405553338843753,0⟩⟩,⟨41104515618377208302563436,1294707051,(Aster71.Swell.naa6 12 60072 236163675 25598458 36044 0 60073 2149365083060 0xc2a0a8bf3c04ac8a09de45293e895ecaef61a5eca36e5cc77539222e3f57bc892026a890af349053de399c51a6f1d2d82ee1af8629f18ba4d1732c7ec82)⟩⟩ Kq
theorem nls0:Vault19.Window 3 24 17 103542000000000000 0 4251081 4430881 0 0 ⟨10000,59098223616,15296,56729446078,0,0⟩:=
 Vault19.buy nbK5 ⟨⟨754248,305309,1138628,626418,2851,0,⟨15215131208039584799918,138781510426847879416,0⟩⟩,⟨38864067524499126315228262,1254527399,(Aster71.Swell.naa6 16 49906 220472452 19209571 33270 0 49908 1198725928404 0x3fbe886975ccd56095212501eec7386e217a9d6c5c2eb4e08bcb3687368087c08634a7a0fdf9572283a656f1a6066c0aa1e222b01fd1f5c23962b0a45ca9c2050b6b1393776b0da1fa9334924aa80e572)⟩⟩ Kq
theorem nls1:Vault19.Window 3 24 17 103542000000000000 0 4430882 4610682 0 0 ⟨10000,59098223616,15296,56729446078,0,0⟩:=
 Vault19.buy nbK5 ⟨⟨769253,315607,1162602,644878,3026,0,⟨17311644910019378911706,146729830215311263425,0⟩⟩,⟨41787751047232328613470408,1282063809,(Aster71.Swell.naa6 43 27944 217384828 4024628 13972 0 34932 348415261200 0x1a1c9f1b9f19a397ca4212e60de7033b3cb13c0e60fa6412badc9be00494063827ca0bd855b469f4cf53a6c610f9a9864d40a0f14cfc8d1c846ee7146a322d917f44cf64708c2ea75c3d218e1c392d69fca13a49c1a6837c17f86ab974fbf6203168430c25f14885540a174955797f0a72657c7fcdcf6045132a098b12a72f346c667e53045b95e0d7c1b29104fab36f2fcab7adee19ddd29730042b3937a3eaf73e1206cb71bf2ccd258b9c9e760244eba1c2dea359dc036c72fda0101b72a0833dcfff5b4d95fc6ba3f1f4efc75)⟩⟩ Kq
theorem nAr2:Vault19.Window 3 24 17 103542000000000000 0 3167880 4610682 0 0 ⟨10000,59098223616,15296,56729446078,0,0⟩:=
 (Vault19.Window.joinL nlr8 (Vault19.Window.joinL nlr9 (Vault19.Window.joinL nls0 nls1)))
theorem nq9n:Broad19.Jet.Tariff.Valid 24 6 ⟨18,3067,3983,986,0,326,0,15296,2145662006⟩:=
 ⟨nq8b,by decide,by decide,by decide⟩
theorem nB7T:Track19 3 24 17 103542000000000000 3167880 4610682 ⟨18,3067,3983,986,0,326,0,15296,2145662006⟩:=
 beginAll (n:=11) nq9n Kq nAr2
theorem nm2r:Slide19.Info 2 1 17 24 17 103542000000000000 101121232779 ⟨17,46,29,1,2,88255⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨101121232779,88255,190,3213660,475600⟩) Kq
theorem nls2:Vault19.Window 3 24 17 103542000000000000 1 3167880 4610682 132178 163282 ⟨10000,58092964000,15486,55076912470,2145662006,15296⟩:=
 Vault19.buy nm2r ⟨⟨729637,311439,1469288,841445,5082,37,⟨31606900655374324557841,9527130171973651493,14334491411255078581472⟩⟩,⟨61339131612334282135000223,1116050314,[(441205,559770794)]⟩⟩ Kq
theorem nAr3:Vault19.Window 3 24 17 103542000000000000 1 3167880 4610682 132178 163282 ⟨10000,58092964000,15486,55076912470,2145662006,15296⟩:=
 nls2
theorem nq9o:Broad19.Jet.Tariff.Valid 24 6 ⟨18,3093,4195,1161,0,130,0,15486,2160401910⟩:=
 ⟨nq8c,by decide,by decide,by decide⟩
theorem nB7U:Track19 3 24 17 103542000000000000 3167880 4610682 ⟨18,3093,4195,1161,0,130,0,15486,2160401910⟩:=
 nB7T.next (m:=163282) (n:=7) Kq nq9o Kq nAr3
theorem nox7:Vault19.Low 3 24 17 103542000000000000 3167880 4610682:=
 nB7U.done (by decide) Kq
theorem ns7P:Vault19.Item 3 24 17 103542 4610682:=
 Vault19.conclude (by decide) (by decide) (by decide) nox7
theorem nl74:SlideBounds19.ResidualFrom 3 24 17 103542 4610682:=
 ns7P.discharge (by decide)
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq8d:Hexa18.Net 132178 20 3160 2297 658 491 912 0 14849 2081503974:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:14+1≤ i
 · exact Hexa18.Shift19.pitch (t:=14) (by decide+kernel) hi hz
 have hl:i≤14:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1570,1394,16860,1,by decide+kernel⟩
 · exact⟨16926,7432,168444,9,by decide+kernel⟩
 · exact⟨5000,0,68074,3,by decide+kernel⟩
 · exact⟨4358,0,76772,3,by decide+kernel⟩
 · exact⟨14849,0,352207,12,by decide+kernel⟩
 · exact⟨1000,0,35286,1,by decide+kernel⟩
 · exact⟨4358,0,199102,5,by decide+kernel⟩
 · exact⟨14849,0,753011,18,by decide+kernel⟩
 · exact⟨5000,0,333892,7,by decide+kernel⟩
 · exact⟨14849,0,1107349,22,by decide+kernel⟩
 · exact⟨14849,0,1301526,24,by decide+kernel⟩
 · exact⟨5000,0,539226,9,by decide+kernel⟩
theorem nq8e:Hexa18.Net 132178 20 3144 3733 1365 393 0 0 15885 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:13+1≤ i
 · exact Hexa18.Shift19.pitch (t:=13) (by decide+kernel) hi hz
 have hl:i≤13:=by omega
 interval_cases i
 · exact⟨4509,0,10982,1,by decide+kernel⟩
 · exact⟨1365,2063,17270,1,by decide+kernel⟩
 · exact⟨4509,3988,62946,3,by decide+kernel⟩
 · exact⟨4095,1396,77808,3,by decide+kernel⟩
 · exact⟨30594,7255,603080,22,by decide+kernel⟩
 · exact⟨1250,0,31097,1,by decide+kernel⟩
 · exact⟨5491,0,174460,5,by decide+kernel⟩
 · exact⟨15885,0,610008,16,by decide+kernel⟩
 · exact⟨2500,0,133514,3,by decide+kernel⟩
 · exact⟨5491,0,329334,7,by decide+kernel⟩
 · exact⟨5000,0,358303,7,by decide+kernel⟩
 · exact⟨625,0,57704,1,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem na8t:Slide19.Info 2 1 14 25 14 99926000000000000 98502921597 ⟨14,48,23,1,2,88302⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨98502921597,88302,261,4404354,377200⟩) Kq
theorem nls7:Vault19.Window 4 25 14 99926000000000000 0 3299875 3628699 0 0 ⟨10000,54779895810,14849,54737279480,0,0⟩:=
 Vault19.buy na8t ⟨⟨867149,349663,1215652,710896,3525,0,⟨21029253114639332652553,275091402987309259202,0⟩⟩,⟨42914542664722028735610580,1049442831,(Aster71.Swell.naa6 19 39225 183312362 11346870 23535 1041862 47071 997336582320 0x282081e3a83197f083475b8e01ccfb9a0194ebcbf2bc221e48f759b2d3943bf02f779a1dc1a275d1e53a9e87053dc848c4b7c50dc0de1d0878fed74b517c41522f5fe257488a4dfd460613602b4ffe8f0f3894fc36b80700ed84e5c63e7a1f)⟩⟩ Kq
theorem nls8:Vault19.Window 4 25 14 99926000000000000 0 3628700 3790824 0 0 ⟨10000,54779895810,14849,54737279480,0,0⟩:=
 Vault19.buy na8t ⟨⟨867149,349663,1181250,711327,3426,0,⟨21159942349600948260346,278734785171806432970,0⟩⟩,⟨42811796621193947918477854,1054740722,(Aster71.Swell.naa6 18 39225 180998629 11620881 23535 3322737 47071 1109479850708 0x12d28225a14c40d3df1099cccbdaed4851ea77cdc46ef3f812a381bfa2d81b488fe802fd4fd963b26cb25550e7b60ad503ae9b639ac560b7051efa3de521cf4755498175c97ce5668c89badae2e95d9716fb02ee724efdae536a4)⟩⟩ Kq
theorem nls9:Vault19.Window 4 25 14 99926000000000000 0 3790825 3952949 0 0 ⟨10000,54779895810,14849,54737279480,0,0⟩:=
 Vault19.buy na8t ⟨⟨867149,356619,1158209,714443,3426,0,⟨22190866797907426643440,293708752041552741345,0⟩⟩,⟨44691058478880118251567421,1078089745,(Aster71.Swell.naa6 20 40005 180436866 12115911 24003 3035009 48008 1139307132880 0x2094435243e551f6c7125c94c05910b486c4bcd9f62cf8296d6a8693b9b9d16aa20c4be93d200e520a910372463779eef6ebb1bda933731888e396db7a4f9b1f329f9fdd377a6a076966d72810d463e3b182c844ff11486e411070ab7eefc1fe97e883899)⟩⟩ Kq
theorem nlt0:Vault19.Window 4 25 14 99926000000000000 0 3952950 4115074 0 0 ⟨10000,54779895810,14849,54737279480,0,0⟩:=
 Vault19.buy na8t ⟨⟨867149,361988,1140191,717466,3422,0,⟨23099004781700339407072,304718859909443821257,0⟩⟩,⟨46515470054306534792144552,1096425383,(Aster71.Swell.naa6 18 40607 179976419 12515283 24364 1321241 48731 1090105306543 0x742af7702829de829a2c2e95b4c43196e580f4f1047992bbed9bb133a0ef0354d486587375758de458688785f8f294add33fc58ad0620e35edf794979d37260cad2c531ee4b51f5c81a7b5556fc069c911141a9b543c7891340f)⟩⟩ Kq
theorem nlt1:Vault19.Window 4 25 14 99926000000000000 0 4115075 4277199 0 0 ⟨10000,54779895810,14849,54737279480,0,0⟩:=
 Vault19.buy na8t ⟨⟨867149,369676,1119142,720700,3427,0,⟨24306974845089686031591,321596621931268704941,0⟩⟩,⟨49343244675622878165946442,1122158618,(Aster71.Swell.naa6 15 49764 182177956 19720500 33176 0 58059 1876258854603 0xbd5a903d771b2ad67359e117a6d565af679a10296848b029c9eb0deccfa704083a9a8af4f8d79619d034a235fc411ce7f7397d6037f64cc53fa67555fc6ccb20f71e01da1680364bb5d36689b)⟩⟩ Kq
theorem nlt2:Vault19.Window 4 25 14 99926000000000000 0 4277200 4439324 0 0 ⟨10000,54779895810,14849,54737279480,0,0⟩:=
 Vault19.buy na8t ⟨⟨867149,377030,1082625,724346,3448,0,⟨25578964097505870156228,336005037204582899971,0⟩⟩,⟨52397138182290388364731532,1145808644,(Aster71.Swell.naa6 11 61092 184389556 27756567 36655 0 61095 971106063615 0x414ee783c5d5e048ffcb473854cddf421cab2b5b08f35cb34920da0c5d624d15974f7202acb1045f7a205d65977714711909c60b3b454c)⟩⟩ Kq
theorem nlt3:Vault19.Window 4 25 14 99926000000000000 0 4439325 4601448 0 0 ⟨10000,54779895810,14849,54737279480,0,0⟩:=
 Vault19.buy na8t ⟨⟨867149,387260,1068134,728681,3494,0,⟨27315277504419944356674,356248823708240647552,0⟩⟩,⟨57387069749469480859519165,1177737261,[(75300,190969820),(131775,228297477),(188251,277604976),(263551,351893776),(320027,418464539),(395327,516396203),(470628,614351303),(564753,736810840),(696529,908273523)]⟩⟩ Kq
theorem nAs5:Vault19.Window 4 25 14 99926000000000000 0 3299875 4601448 0 0 ⟨10000,54779895810,14849,54737279480,0,0⟩:=
 (Vault19.Window.joinL nls7 (Vault19.Window.joinL nls8 (Vault19.Window.joinL nls9 (Vault19.Window.joinL nlt0 (Vault19.Window.joinL nlt1 (Vault19.Window.joinL nlt2 nlt3))))))
theorem nq9r:Broad19.Jet.Tariff.Valid 25 5 ⟨20,3160,2297,658,491,912,0,14849,2081503974⟩:=
 ⟨nq8d,by decide,by decide,by decide⟩
theorem nB7X:Track19 4 25 14 99926000000000000 3299875 4601448 ⟨20,3160,2297,658,491,912,0,14849,2081503974⟩:=
 beginAll (n:=5) nq9r Kq nAs5
theorem nm2C:Slide19.Info 2 1 14 25 14 99926000000000000 98502921597 ⟨14,48,23,1,2,88302⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨98502921597,88302,261,4404354,377200⟩) Kq
theorem nlt4:Vault19.Window 4 25 14 99926000000000000 1 3299875 4601448 132178 168539 ⟨10000,60149200922,15885,56775480000,2081503974,14849⟩:=
 Vault19.buy nm2C ⟨⟨738908,314636,1469288,810326,5671,22,⟨25064495630488199625358,21351521435745099568,8365258641044530766941⟩⟩,⟨44197989024938757703388187,877719309,[(367075,450442069)]⟩⟩ Kq
theorem nAs6:Vault19.Window 4 25 14 99926000000000000 1 3299875 4601448 132178 168539 ⟨10000,60149200922,15885,56775480000,2081503974,14849⟩:=
 nlt4
theorem nq9s:Broad19.Jet.Tariff.Valid 25 5 ⟨20,3144,3733,1365,393,0,0,15885,2160360000⟩:=
 ⟨nq8e,by decide,by decide,by decide⟩
theorem nB7Y:Track19 4 25 14 99926000000000000 3299875 4601448 ⟨20,3144,3733,1365,393,0,0,15885,2160360000⟩:=
 nB7X.next (m:=168539) (n:=6) Kq nq9s Kq nAs6
theorem nox9:Vault19.Low 4 25 14 99926000000000000 3299875 4601448:=
 nB7Y.done (by decide) Kq
theorem ns7V:Vault19.Item 4 25 14 99926 4601448:=
 Vault19.conclude (by decide) (by decide) (by decide) nox9
theorem nl8a:SlideBounds19.ResidualFrom 3 25 14 99926 4601448:=
 ns7V.discharge (by decide)
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nq8f:Hexa18.Net 132178 19 2958 3366 495 37 883 0 14818 2105851334:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:14+1≤ i
 · exact Hexa18.Shift19.pitch (t:=14) (by decide+kernel) hi hz
 have hl:i≤14:=by omega
 interval_cases i
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2756,3403,34488,2,by decide+kernel⟩
 · exact⟨15657,9124,176058,9,by decide+kernel⟩
 · exact⟨5000,0,69343,3,by decide+kernel⟩
 · exact⟨15293,1678,293782,11,by decide+kernel⟩
 · exact⟨7409,0,180415,6,by decide+kernel⟩
 · exact⟨1000,0,35940,1,by decide+kernel⟩
 · exact⟨7409,0,309408,8,by decide+kernel⟩
 · exact⟨7409,0,386759,9,by decide+kernel⟩
 · exact⟨5000,0,341228,7,by decide+kernel⟩
 · exact⟨7409,0,566969,11,by decide+kernel⟩
 · exact⟨7409,0,669810,12,by decide+kernel⟩
 · exact⟨5000,0,552465,9,by decide+kernel⟩
theorem nq8g:Hexa18.Net 132178 19 2326 4195 391 0 899 0 15486 2160360000:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 by_cases hz:15+1≤ i
 · exact Hexa18.Shift19.pitch (t:=15) (by decide+kernel) hi hz
 have hl:i≤15:=by omega
 interval_cases i
 · exact⟨4515,0,10970,1,by decide+kernel⟩
 · exact⟨2580,4195,34840,2,by decide+kernel⟩
 · exact⟨4515,3980,62910,3,by decide+kernel⟩
 · exact⟨4030,1455,78245,3,by decide+kernel⟩
 · exact⟨14517,4196,311614,11,by decide+kernel⟩
 · exact⟨1250,0,31010,1,by decide+kernel⟩
 · exact⟨1097,0,34835,1,by decide+kernel⟩
 · exact⟨7743,0,312240,8,by decide+kernel⟩
 · exact⟨2500,0,133432,3,by decide+kernel⟩
 · exact⟨7743,0,476710,10,by decide+kernel⟩
 · exact⟨7743,0,572437,11,by decide+kernel⟩
 · exact⟨625,0,57879,1,by decide+kernel⟩
 · exact⟨7743,0,788425,13,by decide+kernel⟩
 · exact⟨7743,0,908665,14,by decide+kernel⟩
end Aster71.Contact.Joint19
end
section
namespace Aster71.Contact.Joint19
open Swell MarkMove18 Disc18 Broad19.Jet
theorem nbK7:Slide19.Info 2 1 16 25 16 102677000000000000 100576887914 ⟨16,48,27,1,2,88276⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨100576887914,88276,222,3751858,442800⟩) Kq
theorem nlu0:Vault19.Window 3 25 16 102677000000000000 0 3299875 4016324 0 0 ⟨10000,57087609796,14818,56770992678,0,0⟩:=
 Vault19.buy nbK7 ⟨⟨791656,320453,1137241,647788,2827,0,⟨16561317030017320064466,199472659059801156999,0⟩⟩,⟨43510732838713677203102292,1220365925,(Aster71.Swell.naa6 10 71211 221873858 28876073 47474 0 59345 2004519862345 0x1959b60351e05dd34e937534bcd4a012598eb7457529f161aae6c3a72c28e826a48ced867f7892be6ddcfbb80a4f04dc16bacfb)⟩⟩ Kq
theorem nlu1:Vault19.Window 3 25 16 102677000000000000 0 4016325 4372261 0 0 ⟨10000,57087609796,14818,56770992678,0,0⟩:=
 Vault19.buy nbK7 ⟨⟨791656,320453,1138628,648279,2619,0,⟨16705652120143355656320,209633986511355908445,0⟩⟩,⟨42907395237227796436094947,1253904531,(Aster71.Swell.naa6 22 40692 216117292 11753364 25432 0 40694 604924733658 0x20ca77ea63bc4a0cf28e868cb100833548d1559617265c5a1e2798c6dd6df4187f058777b77dbd9b784b7b7421ea2ca80eaa40bf51c6424a86a8a91479c765c57740a0c8c2c1f76595a50a239ef73a9b5ed7bfe5568fc01bc1a033aa07f5a210b72899f6de7f2ea86ed749d7)⟩⟩ Kq
theorem nlu2:Vault19.Window 3 25 16 102677000000000000 0 4372262 4550230 0 0 ⟨10000,57087609796,14818,56770992678,0,0⟩:=
 Vault19.buy nbK7 ⟨⟨775192,320453,1108147,641958,2786,0,⟨16542715797423230513931,184044203633791352476,0⟩⟩,⟨42966947440543794816727639,1222543631,[(71211,218374396),(142423,265912418),(213635,329374431),(267044,385772202),(320452,461743357),(391664,563108144),(462876,664516527),(551891,791311792),(676511,968860632)]⟩⟩ Kq
theorem nlu3:Vault19.Window 3 25 16 102677000000000000 0 4550231 4728198 0 0 ⟨10000,57087609796,14818,56770992678,0,0⟩:=
 Vault19.buy nbK7 ⟨⟨790755,335696,1162602,658660,2880,0,⟨19062132135605607862431,212273584157230743389,0⟩⟩,⟨50915909353930768625971525,1281602419,[(93248,238621673),(167847,294060493),(242447,363078347),(317046,457505328),(391645,563749166),(466244,670045825),(559493,802958048),(690041,989076919)]⟩⟩ Kq
theorem nAs9:Vault19.Window 3 25 16 102677000000000000 0 3299875 4728198 0 0 ⟨10000,57087609796,14818,56770992678,0,0⟩:=
 (Vault19.Window.joinL nlu0 (Vault19.Window.joinL nlu1 (Vault19.Window.joinL nlu2 nlu3)))
theorem nq9v:Broad19.Jet.Tariff.Valid 25 6 ⟨19,2958,3366,495,37,883,0,14818,2105851334⟩:=
 ⟨nq8f,by decide,by decide,by decide⟩
theorem nB71:Track19 3 25 16 102677000000000000 3299875 4728198 ⟨19,2958,3366,495,37,883,0,14818,2105851334⟩:=
 beginAll (n:=8) nq9v Kq nAs9
theorem nm2E:Slide19.Info 2 1 16 25 16 102677000000000000 100576887914 ⟨16,48,27,1,2,88276⟩:=
 SlideBounds19.Fare.wideInfo (f:=⟨100576887914,88276,222,3751858,442800⟩) Kq
theorem nlu4:Vault19.Window 3 25 16 102677000000000000 1 3299875 4728198 132178 166972 ⟨10000,60373704956,15486,57697640000,2105851334,14818⟩:=
 Vault19.buy nm2E ⟨⟨666858,291778,1469288,735006,4617,28,⟨19836231464618307810055,20447963024311497478,7460779932684354654642⟩⟩,⟨41950664390930600126179143,973126604,[(389037,492251452)]⟩⟩ Kq
theorem nAt0:Vault19.Window 3 25 16 102677000000000000 1 3299875 4728198 132178 166972 ⟨10000,60373704956,15486,57697640000,2105851334,14818⟩:=
 nlu4
theorem nq9w:Broad19.Jet.Tariff.Valid 25 6 ⟨19,2326,4195,391,0,899,0,15486,2160360000⟩:=
 ⟨nq8g,by decide,by decide,by decide⟩
theorem nB72:Track19 3 25 16 102677000000000000 3299875 4728198 ⟨19,2326,4195,391,0,899,0,15486,2160360000⟩:=
 nB71.next (m:=166972) (n:=8) Kq nq9w Kq nAt0
theorem noy1:Vault19.Low 3 25 16 102677000000000000 3299875 4728198:=
 nB72.done (by decide) Kq
theorem ns7X:Vault19.Item 3 25 16 102677 4728198:=
 Vault19.conclude (by decide) (by decide) (by decide) noy1
theorem nl8c:SlideBounds19.ResidualFrom 3 25 16 102677 4728198:=
 ns7X.discharge (by decide)
end Aster71.Contact.Joint19
end
end
section
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise


namespace GablePass19
open SlideBounds19
variable {dep gc : ℕ} {cost : ℕ → ℕ}
open Swell.Gable19 (PriceRow)
structure Pack where
  v : PriceRow
  o : Tiers

variable {a b d e h i j k l m n p q r s u v w x y N U L W : ℕ} {z : Rule} {row : Lane18}

def Window (dep b u gc N r i j m n : ℕ) (cost : ℕ → ℕ) (z : Rule) : Prop :=
  Range b i j m n z (fun L h x s U => Gable19.RidgePlan dep b u gc N L h x s U r cost)

def check (dep b u gc r i j m n p : ℕ) (cost : ℕ → ℕ) (row : Lane18) (z : Rule) (pack : Pack) : Bool :=
  decide (gc=pack.v.g) && GableLedger19.test dep pack.o row b u gc pack.v.cut pack.v.a pack.v.w pack.v.l pack.v.e p &&
    pack.v.check b u i j m n r pack.o.cap cost z

theorem buy (h : Slide19.Info 2 1 u b u N p row) (pack : Pack)
    (ht : check dep b u gc r i j m n p cost row z pack=true) : Window dep b u gc N r i j m n cost z := by
  intro L h₀ x s U hf hh hl hr hm hn hd hg
  obtain ⟨ok,h₁,h₂,he⟩ := h
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨heq,hpay⟩,ht⟩ := ht
  subst gc
  have hv := PriceRow.funded ht hf hh hl hr hm hn hd hg
  exact ⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,_,hpay,hv⟩,he.1,he.2.2⟩

theorem Window.joinL (h₁ : Window dep b u gc N r i k m n cost z) (h₂ : Window dep b u gc N r (k+1) j m n cost z) :
    Window dep b u gc N r i j m n cost z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : L≤k
  · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
  exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg

theorem Window.joinN (h₁ : Window dep b u gc N r i j m k cost z) (h₂ : Window dep b u gc N r i j (k+1) n cost z) :
    Window dep b u gc N r i j m n cost z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : x≤k
  · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
  exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg

def Stock (dep : ℕ) {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (b u W L h gc : ℕ) (μ : I → ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ Mark ρ fam χ n ∧
    ( (∃ cost : ℕ → ℕ, Gable19.RidgePlan dep b u gc W L h n (∑ i, cost (μ i)) (∑ i, χ i) r cost) ∨
      RidgePlan dep b u W L h n (∑ i, μ i) (∑ i,χ i) r )

def Low (dep b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : Form k) (h : ℕ) (μ : I → ℕ),
    Atom F H → Fits fam 132178 → H.totalDegree=b → Raw.index H=u → 
    (∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) →
    924 ≤ h → h ≤ 1107 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    Stock dep ρ fam b u W (altitude (131071+h) H) h (YClip18.excess H) μ



theorem Low.glue (hl : Low dep b u W i L) (hr : Low dep b u W (L+1) j) : Low dep b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  by_cases he : altitude (131071+h) H ≤ L
  · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
  exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj

theorem ofRidge (h : RidgePass19.Low dep b u W i j) : Low dep b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H y μ ha fit hb hu hm hs ht hi hj
  obtain ⟨r,n,χ,hχ,hp,plan⟩ := h k E ρ fam F H y μ ha fit hb hu hm hs ht hi hj
  exact ⟨r,n,χ,hχ,hp,Or.inr plan⟩

theorem conclude (hu₁ : u≤17) (hb₁ : b≤42)
    (cost : j≤1100000000)
    (hcert : Low dep b u (1000000000000*q) (131995*b) j) : RidgePass19.Item dep b u q j := by
  intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj _ hs hdeg hdep
  subst b u
  choose μ hh using fun i => precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
  have hi := (Nat.mul_le_mul_right H.totalDegree
    (show 131995≤131071+D.natDegree by have := τ.floor;omega)).trans
    (altitude_degree _ hr.toAtom.prime.ne_zero)
  obtain ⟨r,n,χ,hχ,hmark,hp⟩ := hcert k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
    hh τ.floor τ.tight hi hj
  have ub : P.degreeOf 3 ≤ 5 := by
    refine degreeOf_le_iff.mpr fun x hx => ?_
    have hc : WeightCap Fin.val (Raw.index H) P := Finset.sup_le_iff.mp hr.full.index.le
    have h₀ : Contact.ord x ≤ Raw.index H := hc x hx
    rw [Contact.ord_eq] at h₀
    omega
  rcases hp with ⟨c₀,hp⟩|hp
  · exact Gable19.ridge_solo τ hr g hφ hf hd hdeg ub hdep hb₁ (by have := hr.full.low;omega)
      hh hχ hmark hp cost hj
  exact MarkMove18.ridge_solo τ hr g hφ hf hd hdeg ub hdep hb₁ (by have := hr.full.low;omega)
    hh hχ hmark hp cost hj

end GablePass19
end Aster71.Contact
end
end
section
/-! Combining the angular ledger with physical trimming. -/
namespace Aster71.Swell.Gable19
open Finset Module Contact Banner Biv Raw Deck
open scoped Classical
local notation "Coord" => Fin 4
variable{k E Φ ι:Type} [Field k][Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:Form k}{D:Polynomial k}
  {π:Labels k →ₗ[k] Labels k}{pin msg:ι→k}{μ:ι→ℕ}
  {o:Tiers}{N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→ Polynomial Φ→ Prop}
  {a w b l t d n y:ℕ}
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
theorem spireSelected(hy:0<y)
  (hr:∀U:Submodule E (Polynomial Φ),U≤Banner.palette l (YClip18.clipped φ a w (a+w-y))→finrank E U≤b)
  (htest:Ledger18.test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀U:Submodule E (Polynomial Φ),U≤roof φ l a w (w+1) →
    Brunn18.Witness k φ l a w d n U→(∀h∈U,h≠0→ ¬P i h)→finrank E U≤L i)
  (hend:∀h∈roof φ l a w (w+1),h≠0→ P t h)
  (hp:YClip18.Ledger φ pin msg μ H D π l a w d n y o.cap→False):
  ∃i y,N i y=true∧ ∃h∈towerSpace φ pin msg μ H D π l a w d n y,
   h∈roof φ l a w (w+1)∧h≠0∧P i h:=by
 let W:=fun r=>towerSpace φ pin msg μ H D π l a w d n r⊓Banner.palette l (YClip18.clipped φ a w (a+w-y))
 have hw:Antitone W:=by
  intro i j hij
  exact inf_le_inf_right _ (slower hij)
 let V:=fun r=>towerSpace φ pin msg μ H D π l a w d n r
 have hle (r:ℕ):V r≤roof φ l a w (w+1):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact project_cap φ (physically_le (archive_le hh.1))
 have sub (r:ℕ):W r≤V r:=inf_le_left
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le ((sub r).trans (hle r))
 simp only[Ledger18.test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,hcost⟩:=htest
 by_contra! hbad
 have hwitness (r:ℕ):Brunn18.Witness k φ l a w d n (V r):=by
  rintro ⟨P,hP,hz⟩
  by_contra! he
  apply hz
  have hle':V r≤ ⊥ := by
   refine Submodule.span_le.mpr ?_
   rintro _ ⟨g,hg,rfl⟩
   exact(he _ (archive_le hg.1) (enters hg))
  exact(hle' hP)
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=by
  intro i y h
  haveI:Module.Finite E (V y):=Submodule.finiteDimensional_of_le (hle y)
  exact(Submodule.finrank_mono (sub y)).trans
   (hbound i y h _ (hle y) (hwitness y) (fun v hv he=>hbad i y h v hv (hle _ hv) he))
 have hi:=hr (W 0) inf_le_right
 have hsum:=(Ledger18.integrate hfin hw hi hpath hc).2.trans hcost
 rw[Nat.Ico_zero_eq_range] at hsum
 refine hp ⟨o.z,_,hsum,?_,?_⟩
 · intro r _ U hu _ hx
   letI:=hfin r
   exact Submodule.finrank_mono (show U≤W r from le_inf hu (hx hy))
 intro h hh h₀
 by_contra hn
 exact hbad t _ ht _ hh h₀ hn (hend _ h₀ hn)
end Aster71.Swell.Gable19
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Swell.SpireLedger19
open Contact Banner
variable {b u g p i j:ℕ} {row:Lane18}
def test (dep:ℕ) (o:Tiers) (row:Lane18) (b u g y a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Ridge19.nodeTest19 row b u a w l e p)
  (fun k=>Brunn18.stemBill b u a w l k dep 15)
  ((l+1)*YClip18.effective b u g y a w) l (Angular18.last 6 row.q u w)
end Aster71.Swell.SpireLedger19
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Gable19
open MarkMove18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18 SpireLedger19
open scoped Classical
local notation "Coord" => Fin 4
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ} {P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E} {δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ} {f h:Polynomial Φ} {V:Submodule E (Polynomial Φ)}
 {o:Tiers} {row:Lane18}
variable {q trim:ℕ}
variable {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [Infinite E] [CharP Φ 2130706433]
 {R H:Form k} {D:Polynomial k} {ι:Type} [Fintype ι] {pin msg:ι→k} {μ:ι→ℕ}
 {π:Labels k →ₗ[k] Labels k} {δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {χ:ι→ℕ} {r t:ℕ} {fee:Price}
variable {dep yc:ℕ} {cost:ℕ→ℕ}
theorem spire_interpolate {x:Fin 4→E} (hh:Raw.Atom R H) (hD:0<D.natDegree)
  (hsmall₀:¬ Stem19.Small k φ δ₀ 15) (hmA:m≤2*a)
  (hlimit:altitude (131071+D.natDegree) H≤10000000)
  (hτ:D.natDegree≤1107) (hu₀:3≤Raw.index H) (hu₁:Raw.index H≤17)
  (S:Axis k) (hlarge:w≤a) (hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,Precision (pin i) (msg i) H (μ i)) (hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r) (hφ:principal φ (toE H)) (hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0) (hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:0<(toE H).degreeOf 3) (hdeep:Brunn18.naq5 φ δ₀ dep) (hx:eval x (toE H)=0) (hse:eval x (pderiv 3 (toE H))≠0)
  (hb':H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q) (hcheck:test dep o row H.totalDegree (Raw.index H) (YClip18.excess H) yc a w l e p=true)
  (hM:Funds H.totalDegree (Raw.index H) (YClip18.excess H) yc a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,cost (μ i)) (∑i,χ i) cost fee):
  ∃i y,Ridge19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈towerSpace φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧Guarded E δ₀ h i:=by
 have h₁:=ledger_forbid hh hD S hf hc hχ hφ hM
 have hne:(toE H)≠0:=base_ne hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(base_degree _).le.trans hM.bounds.1
 have h₃:idx (toE H)≤w:=(base_index _).le.trans hM.bounds.2.1
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[base_degree,base_index];exact hsmall
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[base_degree]
 have htest:Ridge19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p
   (Angular18.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[Ledger18.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<Angular18.last 6 row.q (Raw.index H) w:=by
  simp only[Ridge19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1
 refine spireSelected hM.bounds.2.2.2.2.2.1 (P:=fun i h=>Guarded E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · intro V hV
   exact YClip18.initial_limit hφ hh.prime.ne_zero hM.bounds.1 hM.bounds.2.1 hM.bounds.2.2.2.2.2.2 hM.root hM.rest hV
 · intro i y hnode S hs hwit hbad
   have hi:0< i:=by
    simp only[Ridge19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1
   have hr₀:0<H.degreeOf 3:=by
    rwa[degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)] at hg
   have hu₂:H.degreeOf 3≤Raw.index H/3:=by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro t ht
    have h₀:Contact.ord t≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) ht
    rw[Contact.ord_eq] at h₀
    omega
   refine Brunn18.layer_bound hsmall₀ (by decide) hh hφ hr hn hd hdeep hx hse hb' hu₀ hu₁ hr₀ hu₂
    hlarge hM.bounds.1 hM.bounds.2.1 hi hl hc' ?_ hlimit hs hwit hbad
   unfold limitAt
   have h₀:=Nat.mul_le_mul_right 178286 hmA
   have h₁:=Nat.mul_le_mul_right a hτ
   omega
 intro h h₀ hz
 by_contra hbad
 rw[mul_assoc] at hsm
 have hv₀:=Divisor18.witness hφ hr hn hd hv (by omega) (single φ δ₀) hz h₀ hbad
 exact Angular18.endpoint (d:=6) (u:=Raw.index H) hφ hr hn hQ h₀ hz
  (by simpa only[Angular18.many,lt_self_iff_false,false_and,ite_false] using hv₀)
end Aster71.Swell.Gable19
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:Form k} {D:Polynomial k} {S:Axis k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable {I₀:Finset K} {row:Lane18} {loss:ℕ} {o:Tiers}
namespace Gable19
open MarkMove18
open SpireLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep yc:ℕ} {cost:ℕ→ℕ}
theorem spire_forbid {χ:I→ℕ} {fee:Price}
  (τ:JetTrace18 ρ fam D S)
  (hsmall₀:¬ Stem19.Small k φ δ₀ 15) (hmA:m≤2*a)
  (hlimit:altitude (131071+D.natDegree) H≤10000000)
  (hu₁:Raw.index H≤17)
  (hA:Atom R H) (h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets) (hR:ShortEq k (toE H))
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdg:0<(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:Brunn18.naq5 φ δ₀ dep) (hhz:row.hazard=2)
  (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test dep o row H.totalDegree (Raw.index H) (YClip18.excess H) yc a w l e p=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
  (hη:DiscMark18.IsMark ρ fam I₀ χ n)
  (hf₀:Funds H.totalDegree (Raw.index H) (YClip18.excess H) yc a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,cost (μ i)) (∑i,χ i) cost fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,hlarge,hsmall,_⟩:=hf₀.bounds
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=spire_interpolate hA τ.positive hsmall₀ hmA hlimit τ.tight h.low hu₁ S hlarge hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.vanishes _ hz) (he _ hz) hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.nbb7 (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
 intro z hz
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg hub
 exact stair_slide19 τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)
end Gable19
end Aster71.Swell
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:Form k} {D:Polynomial k} {S:Axis k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable {I₀:Finset K} {row:Lane18} {loss:ℕ} {o:Tiers}
namespace Gable19
open MarkMove18
open SpireLedger19
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
variable {dep yc:ℕ} {cost:ℕ→ℕ}
def SpireBurn (dep b u gc L h n s U r p:ℕ) (cost:ℕ→ℕ) (row:Lane18):Prop:=
 ∃(a w l m e t y₀:ℕ) (o:Tiers) (fee:Price),
  SpireLedger19.test dep o row b u gc y₀ a w l e p=true∧m≤2*a ∧
  Funds b u gc y₀ a w l m e r t L h n o.cap s U cost fee
def SpirePlan (dep b u gc N L h n s U r:ℕ) (cost:ℕ→ℕ):Prop:=
 ∃(p:ℕ) (row:Lane18),Lane18.Allowed b u row ∧
  Grant18 b u N p 0∧Grant18 b u N (p+1) 0 ∧
  SpireBurn dep b u gc L h n s U r p cost row ∧
  row.q=u∧row.hazard=2∧2*(b-1)≤row.s∧2*(u-3)+1≤row.t
variable {mult top:ℕ}
variable {χ:I→ℕ} {N:ℕ}
local notation "active" => clearSet (toE H) jets (hits fam jets H)
theorem spire_solo
  (hsmall₀:¬ Stem19.Small k φ δ₀ 15) (hu₁:Raw.index H ≤17)
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:0<(toE H).degreeOf 3) (hub:(toE H).degreeOf 3≤5)
  (hdeep:Brunn18.naq5 φ δ₀ dep) (hbh:H.totalDegree≤42) (hu:0<Raw.index H)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hplans:SpirePlan dep H.totalDegree (Raw.index H) (YClip18.excess H) N (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,cost (μ i)) (∑i,χ i) r cost)
  (hj:j≤10000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,y₀,o,fee,hcheck,hmA,hfund⟩,hq,hz,hs',ht'⟩:=hplans
 have hv:=hc'.regular hh.full g.toMidSetup hh.large
 have hs:active⊆hits fam jets H:=filter_subset ..
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.large.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short (hj.trans (by decide)) ((base_degree H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (hT hz)).2
 have hweight:WeightCap Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=
  ⟨h'.degree.le,hweight,fun i _=>by omega⟩
 have hrun:Runs18 (toE H) g.d jets T row.s row.t:=by
  exact Runs18.ordinary (g.jets_at h'.inside) h'.vanishes he hl
   (hok.positive.trans hok.spacing) hs' ht'
 rw[zero_add] at hv'
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (width_bound _).trans hh.full.index.le
 exact spire_forbid τ hsmall₀ hmA (hh₁.trans hj) hu₁ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end Gable19
end Aster71.Swell
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 55000
namespace Aster71.Contact.Rack19
open Disc18
theorem payChief:Hexa18.Net 132178 16 5275931 1855509 0 0 0 0 10681016 1412201186614:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨87958201,0,180655598,25,Triple.pitch Kq⟩
 · exact⟨175760247,312309,1083933591,100,Triple.pitch Kq⟩
 · exact⟨87932175,1614433,542122950,50,Triple.pitch Kq⟩
 · exact⟨116023765,4250351,1512816551,100,Triple.pitch Kq⟩
 · exact⟨17672777,0,379125863,20,Triple.pitch Kq⟩
 · exact⟨70594023,0,2276000187,100,Triple.pitch Kq⟩
 · exact⟨58457692,1696311,2652226448,100,Triple.pitch Kq⟩
 · exact⟨53082693,0,2921305922,100,Triple.pitch Kq⟩
 · exact⟨23567731,0,1624063040,50,Triple.pitch Kq⟩
 · exact⟨10512879,0,898370646,25,Triple.pitch Kq⟩
 · exact⟨37823659,0,3947117854,100,Triple.pitch Kq⟩
 · exact⟨17152903,0,2152411958,50,Triple.pitch Kq⟩
 · exact⟨31553491,0,4646371271,100,Triple.pitch Kq⟩
 · exact⟨14719213,0,2481781317,50,Triple.pitch Kq⟩
 · exact⟨27465413,0,5295731555,100,Triple.pitch Kq⟩
theorem payChief_3{L S:ℕ}(h:Slopes 19 9 3 2500 L S):
  7131440*S+28283342978000≤10681016*L+28203611607904:=by
 exact h payChief Dp Dp Dp Dp
theorem payTall:Hexa18.Net 132178 16 5306535 1824905 0 0 0 0 10485760 1412201185314:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨87958201,0,180655598,25,Triple.pitch Kq⟩
 · exact⟨87958201,0,541966794,50,Triple.pitch Kq⟩
 · exact⟨86277351,1655973,552051894,50,Triple.pitch Kq⟩
 · exact⟨111634587,10834119,1540480393,100,Triple.pitch Kq⟩
 · exact⟨3513713,0,76140447,4,Triple.pitch Kq⟩
 · exact⟨70282461,0,2282598209,100,Triple.pitch Kq⟩
 · exact⟨58576143,0,2655724351,100,Triple.pitch Kq⟩
 · exact⟨13112859,0,736055736,25,Triple.pitch Kq⟩
 · exact⟨4671681,0,326712440,10,Triple.pitch Kq⟩
 · exact⟨41753461,0,3610013964,100,Triple.pitch Kq⟩
 · exact⟨37600623,0,3961962438,100,Triple.pitch Kq⟩
 · exact⟨34132617,0,4318446662,100,Triple.pitch Kq⟩
 · exact⟨7804086,0,1169327641,25,Triple.pitch Kq⟩
 · exact⟨29176957,0,4991248563,100,Triple.pitch Kq⟩
 · exact⟨27256689,0,5320989815,100,Triple.pitch Kq⟩
theorem payTall_3{L S:ℕ}(h:Slopes 19 9 3 2500 L S):
  7131440*S+27768912609280≤10485760*L+28203611587104:=by
 exact h payTall Dp Dp Dp Dp
theorem payMinor:Hexa18.Net 132178 16 5099454 2031986 0 0 0 0 10485760 1423735524851:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨85739479,0,185093042,25,Triple.pitch Kq⟩
 · exact⟨83493735,4491487,555279129,50,Triple.pitch Kq⟩
 · exact⟨166638110,12186833,1139603340,100,Triple.pitch Kq⟩
 · exact⟨109781725,13613411,1574158531,100,Triple.pitch Kq⟩
 · exact⟨86873727,0,1944570333,100,Triple.pitch Kq⟩
 · exact⟨69255063,0,2335155647,100,Triple.pitch Kq⟩
 · exact⟨29526457,0,1338731062,50,Triple.pitch Kq⟩
 · exact⟨52638739,0,2977023206,100,Triple.pitch Kq⟩
 · exact⟨46540079,0,3319144460,100,Triple.pitch Kq⟩
 · exact⟨41413381,0,3677276244,100,Triple.pitch Kq⟩
 · exact⟨18592903,0,2021185718,50,Triple.pitch Kq⟩
 · exact⟨8421503,0,1102693958,25,Triple.pitch Kq⟩
 · exact⟨15617797,0,2368572057,50,Triple.pitch Kq⟩
 · exact⟨29066579,0,5068936161,100,Triple.pitch Kq⟩
 · exact⟨27068549,0,5414157215,100,Triple.pitch Kq⟩
theorem payMinor_3{L S:ℕ}(h:Slopes 19 9 3 3600 L S):
  7131440*S+27931767734272≤10485760*L+28388161019696:=by
 exact h payMinor Dp Dp Dp Dp
theorem paySparse:Hexa18.Net 132178 16 4741770 2389670 0 0 0 0 10485760 1443658467872:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨65525713,0,154206174,20,Triple.pitch Kq⟩
 · exact⟨36637084,8632973,289136577,25,Triple.pitch Kq⟩
 · exact⟨156418543,27516184,1200920742,100,Triple.pitch Kq⟩
 · exact⟨106581328,18414007,1632329708,100,Triple.pitch Kq⟩
 · exact⟨8519983,0,201549057,10,Triple.pitch Kq⟩
 · exact⟨13496093,0,485187317,20,Triple.pitch Kq⟩
 · exact⟨15228941,0,671415506,25,Triple.pitch Kq⟩
 · exact⟨13240566,0,758419464,25,Triple.pitch Kq⟩
 · exact⟨11558704,0,852249260,25,Triple.pitch Kq⟩
 · exact⟨40825969,0,3793456356,100,Triple.pitch Kq⟩
 · exact⟨36469303,0,4181259518,100,Triple.pitch Kq⟩
 · exact⟨33875289,0,4494687389,100,Triple.pitch Kq⟩
 · exact⟨7817211,0,1210123141,25,Triple.pitch Kq⟩
 · exact⟨7218982,0,1300780788,25,Triple.pitch Kq⟩
 · exact⟨1337179,0,278754115,5,Triple.pitch Kq⟩
theorem paySparse_3{L S:ℕ}(h:Slopes 19 9 3 5500 L S):
  7131440*S+28213061877760≤10485760*L+28706928108032:=by
 exact h paySparse Dp Dp Dp Dp
theorem payNear:Hexa18.Net 132178 16 4184418 2947022 0 0 0 0 10485760 1475115746532:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨303424327,0,819439346,100,Triple.pitch Kq⟩
 · exact⟨115017435,73389457,1229159019,100,Triple.pitch Kq⟩
 · exact⟨139480587,51740549,1302548478,100,Triple.pitch Kq⟩
 · exact⟨100464744,27588883,1730880996,100,Triple.pitch Kq⟩
 · exact⟨41215301,0,1064689779,50,Triple.pitch Kq⟩
 · exact⟨3828477,0,115872772,5,Triple.pitch Kq⟩
 · exact⟨63599837,0,2705873942,100,Triple.pitch Kq⟩
 · exact⟨13330041,0,782171214,25,Triple.pitch Kq⟩
 · exact⟨45651399,0,3555472460,100,Triple.pitch Kq⟩
 · exact⟨10471653,0,966657205,25,Triple.pitch Kq⟩
 · exact⟨35400121,13077958,4317291204,100,Triple.pitch Kq⟩
 · exact⟨6885229,0,921471649,20,Triple.pitch Kq⟩
 · exact⟨15619833,0,2505585173,50,Triple.pitch Kq⟩
 · exact⟨28970517,0,5373107658,100,Triple.pitch Kq⟩
 · exact⟨25778825,9520871,5807020275,100,Triple.pitch Kq⟩
theorem payNear_3{L S:ℕ}(h:Slopes 19 9 3 8500 L S):
  7131440*S+28651381325824≤10485760*L+29210244566592:=by
 exact h payNear Dp Dp Dp Dp
theorem payRaw:Hexa18.Net 132178 16 3219320 3912120 0 0 0 0 11043560 1540651746663:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨63249708,0,230072584,25,Triple.pitch Kq⟩
 · exact⟨68933146,115132539,1380435507,100,Triple.pitch Kq⟩
 · exact⟨149136461,38866051,1370090620,100,Triple.pitch Kq⟩
 · exact⟨52343607,0,941427109,50,Triple.pitch Kq⟩
 · exact⟨94097814,27229643,2020516418,100,Triple.pitch Kq⟩
 · exact⟨4147656,0,117863456,5,Triple.pitch Kq⟩
 · exact⟨62388741,0,2940070806,100,Triple.pitch Kq⟩
 · exact⟨11463260,6747784,875571160,25,Triple.pitch Kq⟩
 · exact⟨51336197,0,3547497953,100,Triple.pitch Kq⟩
 · exact⟨43410259,0,4057121165,100,Triple.pitch Kq⟩
 · exact⟨39950891,0,4393535848,100,Triple.pitch Kq⟩
 · exact⟨7340921,0,950627752,20,Triple.pitch Kq⟩
 · exact⟨32905827,0,5208270338,100,Triple.pitch Kq⟩
 · exact⟨26753271,16188961,5860441283,100,Triple.pitch Kq⟩
 · exact⟨7100164,0,1491638860,25,Triple.pitch Kq⟩
theorem payRaw_3{L S:ℕ}(h:Slopes 19 9 3 14750 L S):
  7131440*S+30811214155760≤11043560*L+30258820568688:=by
 exact h payRaw Dp Dp Dp Dp
theorem payLoose:Hexa18.Net 132178 16 1784369 1361567 1992752 0 0 0 10485760 1540651745363:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨63249708,0,230072584,25,Triple.pitch Kq⟩
 · exact⟨99637600,3722757,574501636,50,Triple.pitch Kq⟩
 · exact⟨6633753,0,53895540,4,Triple.pitch Kq⟩
 · exact⟨57299141,0,891453576,50,Triple.pitch Kq⟩
 · exact⟨1048576,0,19401358,1,Triple.pitch Kq⟩
 · exact⟨42099407,0,1165444325,50,Triple.pitch Kq⟩
 · exact⟨16555717,0,707952304,25,Triple.pitch Kq⟩
 · exact⟨11776851,0,630337427,20,Triple.pitch Kq⟩
 · exact⟨13506211,0,856371920,25,Triple.pitch Kq⟩
 · exact⟨2383167,0,191061382,5,Triple.pitch Kq⟩
 · exact⟨41782511,0,4271628665,100,Triple.pitch Kq⟩
 · exact⟨19561671,0,2281442513,50,Triple.pitch Kq⟩
 · exact⟨9071763,0,1224495555,25,Triple.pitch Kq⟩
 · exact⟨8316082,0,1323363230,25,Triple.pitch Kq⟩
 · exact⟨31155187,0,5633222172,100,Triple.pitch Kq⟩
theorem payLoose_3{L S:ℕ}(h:Slopes 19 9 3 14750 L S):
  7131440*S+28971692720128≤10485760*L+30258820547888:=by
 exact h payLoose Dp Dp Dp Dp
theorem payLoose_4{L S:ℕ}(h:Slopes 19 9 4 14750 L S):
  7131440*S+29851007320064≤10485760*L+30587633009885:=by
 exact h payLoose Dp Dp Dp Dp
theorem payLoose_5{L S:ℕ}(h:Slopes 19 9 5 14750 L S):
  7131440*S+30373395300352≤10485760*L+30916445471882:=by
 exact h payLoose Dp Dp Dp Dp
theorem payLoose_6{L S:ℕ}(h:Slopes 19 9 6 14750 L S):
  7131440*S+30373395300352≤10485760*L+31245257933879:=by
 exact h payLoose Dp Dp Dp Dp
theorem payLoose_7{L S:ℕ}(h:Slopes 19 9 7 14750 L S):
  7131440*S+30895783280640≤10485760*L+31574070395876:=by
 exact h payLoose Dp Dp Dp Dp
theorem payLoose_8{L S:ℕ}(h:Slopes 19 9 8 14750 L S):
  7131440*S+31775097880576≤10485760*L+31902882857873:=by
 exact h payLoose Dp Dp Dp Dp
theorem payLoose_9{L S:ℕ}(h:Slopes 19 9 9 14750 L S):
  7131440*S+31775097880576≤10485760*L+32231695319870:=by
 exact h payLoose Dp Dp Dp Dp
end Aster71.Contact.Rack19
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 55000
namespace Aster71.Contact.Rack19
open Disc18
theorem payJoint:Hexa18.Net 132178 15 2379656 1436638 523464 382886 628444 0 10485760 1476522788340:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨75585426,0,205401148,25,by decide+kernel⟩
 · exact⟨115190840,75103351,1227651978,100,by decide+kernel⟩
 · exact⟨138666888,52825481,1307430672,100,by decide+kernel⟩
 · exact⟨114583789,0,1660736954,100,by decide+kernel⟩
 · exact⟨97447571,0,1905444493,100,by decide+kernel⟩
 · exact⟨43483353,0,1050514775,50,by decide+kernel⟩
 · exact⟨713144,0,24923372,1,by decide+kernel⟩
 · exact⟨29714333,0,1455876816,50,by decide+kernel⟩
 · exact⟨28147623,0,1538912381,50,by decide+kernel⟩
 · exact⟨12545204,0,853125532,25,by decide+kernel⟩
 · exact⟨11080286,0,952276462,25,by decide+kernel⟩
 · exact⟨40793331,0,4113504210,100,by decide+kernel⟩
 · exact⟨37840683,0,4412922987,100,by decide+kernel⟩
 · exact⟨8736684,0,1187090096,25,by decide+kernel⟩
theorem payJoint_4{L S:ℕ}(h:Slopes 19 9 4 8500 L S):
  7131440*S+29449521201152≤10485760*L+29625698654540:=by
 exact h payJoint Dp Dp Dp Dp
theorem payJoint_5{L S:ℕ}(h:Slopes 19 9 5 8500 L S):
  7131440*S+29851858239488≤10485760*L+30018640073560:=by
 exact h payJoint Dp Dp Dp Dp
theorem payJoint_6{L S:ℕ}(h:Slopes 19 9 6 8500 L S):
  7131440*S+30016601063424≤10485760*L+30411581492580:=by
 exact h payJoint Dp Dp Dp Dp
theorem payJoint_7{L S:ℕ}(h:Slopes 19 9 7 8500 L S):
  7131440*S+30418938101760≤10485760*L+30804522911600:=by
 exact h payJoint Dp Dp Dp Dp
theorem payJoint_8{L S:ℕ}(h:Slopes 19 9 8 8500 L S):
  7131440*S+31197881171968≤10485760*L+31197464330620:=by
 exact h payJoint Dp Dp Dp Dp
theorem payJoint_9{L S:ℕ}(h:Slopes 19 9 9 8500 L S):
  7131440*S+31362623995904≤10485760*L+31590405749640:=by
 exact h payJoint Dp Dp Dp Dp
end Aster71.Contact.Rack19
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Aster71.Contact.Rack19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
def Rates(b u L δ:ℕ):Prop:=
 b=19∧u=9 ∧
 ((L≤132178*19+20000∧δ≤6450) ∨
  (L≤132178*19+50000∧δ≤5900) ∨
  (L≤132178*19+100000∧δ≤5000)∨δ≤4550)
instance (b u L δ:ℕ):Decidable (Rates b u L δ):=by
 unfold Rates
 infer_instance
def Surcharge(b u L m δ:ℕ):Prop:=
 b=19∧u=9 ∧
 (m≤3600∨(m≤5500∧1200≤δ)∨(m≤8500∧7500≤δ) ∨
  (m≤14750∧L≤132178*19+180000∧45000≤δ)∨(m≤14750∧77000≤δ))
instance (b u L m δ:ℕ):Decidable (Surcharge b u L m δ):=by
 unfold Surcharge
 infer_instance
theorem prefix_bound{n L S δ:ℕ}(hn:3≤n)(ht:n≤9)
  (h:Slopes 19 9 n 2500 L S)(hc:Rates 19 9 L δ):
  178286*S+262144*δ≤262144*(L+46108):=by
 have hh:=hc.2.2
 have hd:δ≤6450:=by omega
 interval_cases n
 · have h₁:=payChief_3 h
   have h₂:=payTall_3 h
   omega
 · have:=payJoint_4 (h.raise (by decide))
   omega
 · have:=payJoint_5 (h.raise (by decide))
   omega
 · have:=payJoint_6 (h.raise (by decide))
   omega
 · have:=payJoint_7 (h.raise (by decide))
   omega
 · have:=payJoint_8 (h.raise (by decide))
   omega
 · have:=payJoint_9 (h.raise (by decide))
   omega
theorem suffix_bound{n L S m δ:ℕ}(hn:3≤n)(ht:n≤9)
  (h:Slopes 19 9 n m L S)(hc:Surcharge 19 9 L m δ):
  178286*S≤262144*(L+46108+δ):=by
 have hh:=hc.2.2
 have ht':m≤14750:=by omega
 by_cases he:n=3
 · subst n
   rcases hh with hm|⟨hm,hd⟩|⟨hm,hd⟩|⟨hm,hl,hd⟩|⟨hm,hd⟩
   · have:=payMinor_3 (h.raise hm)
     omega
   · have:=paySparse_3 (h.raise hm)
     omega
   · have:=payNear_3 (h.raise hm)
     omega
   · have:=payRaw_3 (h.raise hm)
     omega
   · have:=payLoose_3 (h.raise hm)
     omega
 have hn':4≤n:=by omega
 clear hn
 by_cases hm:m≤8500
 · have h':Slopes 19 9 n 8500 L S:=h.raise hm
   interval_cases n
   · have:=payJoint_4 h'
     omega
   · have:=payJoint_5 h'
     omega
   · have:=payJoint_6 h'
     omega
   · have:=payJoint_7 h'
     omega
   · have:=payJoint_8 h'
     omega
   · have:=payJoint_9 h'
     omega
 have hd:45000≤δ:=by omega
 have h':Slopes 19 9 n 14750 L S:=h.raise ht'
 interval_cases n
 · have:=payLoose_4 h'
   omega
 · have:=payLoose_5 h'
   omega
 · have:=payLoose_6 h'
   omega
 · have:=payLoose_7 h'
   omega
 · have:=payLoose_8 h'
   omega
 · have:=payLoose_9 h'
   omega
variable{k:Type} [Field k][CharP k 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{μ:I→ℕ}
 {δ m:ℕ}
theorem no0i(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
  (hh:H≠0)(hb:H.totalDegree=19)(hu:Raw.index H=9)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))(hl:Linear ρ fam 2500)
  (hc:Rates 19 9 (altitude 132178 H) δ):
  178286*(∑i,μ i)+262144*δ≤262144*(altitude 132178 H+46108):=by
 obtain⟨n,h₁,h₂,_,h₃⟩:=slopes E hh hb hu hm hl
 exact prefix_bound h₁ h₂ h₃ hc
theorem no0j(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
  (hh:H≠0)(hb:H.totalDegree=19)(hu:Raw.index H=9)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))(hl:Linear ρ fam m)
  (hc:Surcharge 19 9 (altitude 132178 H) m δ):
  178286*(∑i,μ i)≤262144*(altitude 132178 H+46108+δ):=by
 obtain⟨n,h₁,h₂,_,h₃⟩:=slopes E hh hb hu hm hl
 exact suffix_bound h₁ h₂ h₃ hc
end Aster71.Contact.Rack19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace GablePass19
open SlideBounds19
variable{dep gc:ℕ}{cost:ℕ→ℕ}
open Scalar7109.Discs DiscMark18 BoxOrder19
open Rack19 (Linear)
variable{k₁:Type} [Field k₁][CharP k₁ 2130706433]
 {ρ:K →+* k₁}{fam:Family}{P H:Form k₁}{μ:I→ℕ}
 {δ ε α β B:ℕ}
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:Lane18}
theorem topLine(ρ:K →+* k₁)(fit:Fits fam 132178):Linear ρ fam 14750:=by
 intro Q hp hq
 have ht:=(BoxTiny19.fits_data ρ fit).linear (grid_inj ρ) IRSProfile.card_index hp hq
 have ho:132178≤height 132178 Q:=by
  simpa only[hq,mul_one] using height_floor hp.ne_zero 132178
 omega
def wage(δ ε α:ℕ):Rule:=
 ⟨178286,262144*(132178+δ),262144,262144*(178286+ε),
  if α=0 then 0 else 262144*(132178+α),if α=0 then 0 else 262144⟩
def bought(dep b u gc W i j α δ ε:ℕ):=
 Window dep b u gc W (if α=0 then 0 else 1) i j (if α=0 then 0 else 132178)
  (if α=0 then 0 else 178286-α) id (wage δ ε α)
theorem bought.accept(p:bought dep b u gc W i j α δ ε)
  (fit:Fits fam 132178)(hs:α=0∨ ¬Linear ρ fam α)
  (hf:924≤h)(hh:h≤1107)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L)
  (hu:178286*(∑i,μ i)+262144*(δ+h*b)≤262144*(L+1107*b+46108+ε)):
  Stock dep ρ fam b u W L h gc μ:=by
 unfold bought at p
 rcases hs with rfl|hs
 · simp only[if_true] at p
   refine⟨0,0,fun _=>0,fun _=>le_rfl,unmarked ρ fam,Or.inl ⟨id,?_⟩⟩
   apply p _ _ _ _ _ hf hh hl hr le_rfl le_rfl hd
   simp only[Rule.Holds,wage,if_true,id]
   constructor<;>omega
 by_cases hz:α=0
 · subst α
   simp only[if_true] at p
   refine⟨0,0,fun _=>0,fun _=>le_rfl,unmarked ρ fam,Or.inl ⟨id,?_⟩⟩
   apply p _ _ _ _ _ hf hh hl hr le_rfl le_rfl hd
   simp only[Rule.Holds,wage,if_true,id]
   constructor<;>omega
 unfold Linear at hs
 push Not at hs
 obtain⟨Q,hQ,hq,hfee⟩:=hs
 let χ:=agree (grid ρ) (word ρ fam) Q
 have hc:∀i,χ i≤1:=agree_le hQ hq _ _
 have hlim: ∑i,χ i≤262144:=by
  have h₀:=sum_le_sum (s:=univ) fun i _=>hc i
  rwa[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,mul_one] at h₀
 have hmark:Mark ρ fam χ (height 132178 Q):=
  fun _ hT _ hm=>mark_tail hQ hq fit ρ hT hm
 have ho:132178≤height 132178 Q:=by
  simpa only[hq,mul_one] using height_floor hQ.ne_zero 132178
 change 262144*(height 132178 Q+α)<178286*(∑i,χ i) at hfee
 simp only[if_neg hz] at p
 refine⟨1,_,χ,hc,hmark,Or.inl ⟨id,?_⟩⟩
 apply p _ _ _ _ _ hf hh hl hr ho (by omega) hd
 simp only[Rule.Holds,wage,if_neg hz,id]
 constructor
 · omega
 · exact le_trans (by ring_nf;exact le_rfl:
    262144*(132178+α)+262144*height 132178 Q ≤
    262144*(height 132178 Q+α)+262144*132178)
    (Nat.add_le_add_right hfee.le _)
end GablePass19
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace GablePass19
open SlideBounds19
variable{dep gc:ℕ}{cost:ℕ→ℕ}
open Scalar7109.Discs DiscMark18 BoxOrder19
open Rack19 (Linear)
variable{k₁:Type} [Field k₁][CharP k₁ 2130706433]
 {ρ:K →+* k₁}{fam:Family}{P H:Form k₁}{μ:I→ℕ}
 {δ ε α β B:ℕ}
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:Lane18}
def standard(dep b u W i j α δ ε:ℕ):=
 RidgePass19.Window dep b u W (if α=0 then 0 else 1) i j (if α=0 then 0 else 132178)
  (if α=0 then 0 else 178286-α) (wage δ ε α)
theorem standard.accept(p:standard dep b u W i j α δ ε)
  (fit:Fits fam 132178)(hs:α=0∨ ¬Linear ρ fam α)
  (hf:924≤h)(hh:h≤1107)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L)
  (hu:178286*(∑i,μ i)+262144*(δ+h*b)≤262144*(L+1107*b+46108+ε)):
  Stock dep ρ fam b u W L h gc μ:=by
 unfold standard at p
 rcases hs with rfl|hs
 · simp only[if_true] at p
   refine⟨0,0,fun _=>0,fun _=>le_rfl,unmarked ρ fam,Or.inr ?_⟩
   apply p _ _ _ _ _ hf hh hl hr le_rfl le_rfl hd
   simp only[Rule.Holds,wage,if_true,id]
   constructor<;>omega
 by_cases hz:α=0
 · subst α
   simp only[if_true] at p
   refine⟨0,0,fun _=>0,fun _=>le_rfl,unmarked ρ fam,Or.inr ?_⟩
   apply p _ _ _ _ _ hf hh hl hr le_rfl le_rfl hd
   simp only[Rule.Holds,wage,if_true,id]
   constructor<;>omega
 unfold Linear at hs
 push Not at hs
 obtain⟨Q,hQ,hq,hfee⟩:=hs
 let χ:=agree (grid ρ) (word ρ fam) Q
 have hc:∀i,χ i≤1:=agree_le hQ hq _ _
 have hlim: ∑i,χ i≤262144:=by
  have h₀:=sum_le_sum (s:=univ) fun i _=>hc i
  rwa[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,mul_one] at h₀
 have hmark:Mark ρ fam χ (height 132178 Q):=
  fun _ hT _ hm=>mark_tail hQ hq fit ρ hT hm
 have ho:132178≤height 132178 Q:=by
  simpa only[hq,mul_one] using height_floor hQ.ne_zero 132178
 change 262144*(height 132178 Q+α)<178286*(∑i,χ i) at hfee
 simp only[if_neg hz] at p
 refine⟨1,_,χ,hc,hmark,Or.inr ?_⟩
 apply p _ _ _ _ _ hf hh hl hr ho (by omega) hd
 simp only[Rule.Holds,wage,if_neg hz,id]
 constructor
 · omega
 · exact le_trans (by ring_nf;exact le_rfl:
    262144*(132178+α)+262144*height 132178 Q ≤
    262144*(height 132178 Q+α)+262144*132178)
    (Nat.add_le_add_right hfee.le _)
def Limit(b u q β δ ε:ℕ):Prop:=
 ∀{k:Type} [Field k] [CharP k 2130706433] {ρ:K →+* k} {fam:Family}
  {H:Form k}{μ:I→ℕ}(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433],
  H≠0→H.totalDegree=b→Raw.index H=u →
  (∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
  Linear ρ fam β→altitude 132178 H≤q →
  178286*(∑i,μ i)+262144*δ≤262144*(altitude 132178 H+46108+ε)
def Band(dep b u W i j gc α β:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(P H:Form k)(h:ℕ)(μ:I→ℕ),
  Atom P H→Fits fam 132178→H.totalDegree=b→Raw.index H=u →
  (∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
  924≤h→h≤1107→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  YClip18.excess H=gc→(α=0∨ ¬ Linear ρ fam α)→ Linear ρ fam β →
  Stock dep ρ fam b u W (altitude (131071+h) H) h gc μ
theorem Band.take(p:bought dep b u gc W i j α δ ε∨standard dep b u W i j α δ ε)
  (hh₀:Limit b u (j+183*b) β δ ε):Band dep b u W i j gc α β:=by
 intro k E _ _ _ _ _ _ _ ρ fam P H h μ ha fit hb hu hm hf hh hl hr _ hα hβ
 have hd:=altitude_degree (131071+h) ha.prime.ne_zero
 have hs:=BoxFlight19.pole_gap H hh
 rw[hb] at hd hs
 have hq:=Nat.mul_le_mul_right b hf
 rw[Nat.add_mul] at hd
 have hm':=hh₀ E ha.prime.ne_zero hb hu hm hβ (by omega)
 have hd':(131071+h)*b≤altitude (131071+h) H:=by rw[Nat.add_mul];exact hd
 rcases p with hp|hp
 · exact hp.accept fit hα hf hh hl hr hd' (by omega)
 exact hp.accept fit hα hf hh hl hr hd' (by omega)
theorem Band.height(p:Band dep b u W i k gc α β)(q:Band dep b u W (k+1) j gc α β):
  Band dep b u W i j gc α β:=by
 intro k₀ E _ _ _ _ _ _ _ ρ fam P H h μ ha fit hb hu hm hf hh hl hr
 rcases le_or_gt (altitude (131071+h) H) k with he|he
 · exact p k₀ E ρ fam P H h μ ha fit hb hu hm hf hh hl he
 exact q k₀ E ρ fam P H h μ ha fit hb hu hm hf hh he hr
theorem Band.line(p:Band dep b u W i j gc α x)(q:Band dep b u W i j gc x β):
  Band dep b u W i j gc α β:=by
 intro k E _ _ _ _ _ _ _ ρ fam P H h μ ha fit hb hu hm hf hh hl hr he hα hβ
 by_cases hx:Linear ρ fam x
 · exact p k E ρ fam P H h μ ha fit hb hu hm hf hh hl hr he hα hx
 exact q k E ρ fam P H h μ ha fit hb hu hm hf hh hl hr he (Or.inr hx) hβ
theorem Band.all(p:∀gc≤u,Band dep b u W i j gc 0 14750):Low dep b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam P H h μ ha fit hb hu hm hf hh hl hr
 exact p _ ((YClip18.excess_le H).trans_eq hu) k E ρ fam P H h μ ha fit hb hu hm hf hh hl hr
  rfl (Or.inl rfl) (topLine ρ fit)
end GablePass19
end Aster71.Contact
end
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace GablePass19
open SlideBounds19
variable{dep gc:ℕ}{cost:ℕ→ℕ}
open Scalar7109.Discs DiscMark18 BoxOrder19
open Rack19 (Linear)
variable{k₁:Type} [Field k₁][CharP k₁ 2130706433]
 {ρ:K →+* k₁}{fam:Family}{P H:Form k₁}{μ:I→ℕ}
 {δ ε α β B:ℕ}
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:Lane18}
open Rack19
def plan19(q β δ ε:ℕ):Prop:=
 (β=2500∧Rates 19 9 q δ)∨(β=3600∧δ≤2580) ∨
 (δ=0∧Surcharge 19 9 q β ε)
instance:Decidable (plan19 q β δ ε):=by unfold plan19;infer_instance
private theorem second{n L S:ℕ}(hn:3≤n)(ht:n≤9)
  (h:Slopes 19 9 n 3600 L S):
  178286*S+262144*2580≤262144*(L+46108):=by
 interval_cases n
 · have:=payMinor_3 h
   omega
 · have:=payJoint_4 (h.raise (by decide))
   omega
 · have:=payJoint_5 (h.raise (by decide))
   omega
 · have:=payJoint_6 (h.raise (by decide))
   omega
 · have:=payJoint_7 (h.raise (by decide))
   omega
 · have:=payJoint_8 (h.raise (by decide))
   omega
 · have:=payJoint_9 (h.raise (by decide))
   omega
private theorem rate_down(h:Rates 19 9 q δ)(hq:L≤q):Rates 19 9 L δ:=by
 refine⟨rfl,rfl,?_⟩
 rcases h.2.2 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|d
 · exact Or.inl ⟨hq.trans a,b⟩
 · exact Or.inr (Or.inl ⟨hq.trans a,b⟩)
 · exact Or.inr (Or.inr (Or.inl ⟨hq.trans a,b⟩))
 exact Or.inr (Or.inr (Or.inr d))
private theorem charge_down(h:Surcharge 19 9 q β ε)(hq:L≤q):
  Surcharge 19 9 L β ε:=by
 refine⟨rfl,rfl,?_⟩
 rcases h.2.2 with h|h|h|⟨a,b,c⟩|h
 · exact Or.inl h
 · exact Or.inr (Or.inl h)
 · exact Or.inr (Or.inr (Or.inl h))
 · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,hq.trans b,c⟩)))
 exact Or.inr (Or.inr (Or.inr (Or.inr h)))
private theorem freeCost{X₀ Y₀ z₀:ℕ}(h:X₀≤Y₀):X₀+z₀*0≤Y₀:=by
 rw[Nat.mul_zero,Nat.add_zero]
 exact h
theorem use19(h:plan19 q β δ ε):Limit 19 9 q β δ ε:=by
 intro k _ _ ρ fam H μ E _ _ _ _ _ hh hb hu hm hl hq
 rcases h with ⟨hβ,h⟩|⟨hβ,h⟩|⟨hδ,h⟩
 · rw[hβ] at hl
   exact(no0i E hh hb hu hm hl (rate_down h hq)).trans
    (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
 · rw[hβ] at hl
   obtain⟨n,h₁,h₂,_,h₃⟩:=slopes E hh hb hu hm hl
   exact((Nat.add_le_add_left (Nat.mul_le_mul_left 262144 h) _).trans
    (second h₁ h₂ h₃)).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
 rw[hδ]
 have ht:=no0j E hh hb hu hm hl (charge_down h hq)
 exact freeCost (z₀:=262144) ht
theorem nab6(p:standard dep b u W i j α δ ε)
  (hh:Limit b u (j+183*b) β δ ε):Band dep b u W i j gc α β:=
 Band.take (Or.inr p) hh
theorem nab2(p:bought dep b u gc W i j α δ ε)
  (hh:Limit b u (j+183*b) β δ ε):Band dep b u W i j gc α β:=
 Band.take (Or.inl p) hh
end GablePass19
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace Spire19
open SlideBounds19
variable{dep gc:ℕ}{cost:ℕ→ℕ}
open Swell.Gable19 (PriceRow)
structure Pack where
 v:PriceRow
 o:Tiers
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:Lane18}
def Window(dep b u gc N r i j m n:ℕ)(cost:ℕ→ℕ)(z:Rule):Prop:=
 Range b i j m n z (fun L h x s U=>Gable19.SpirePlan dep b u gc N L h x s U r cost)
def check(dep b u gc r i j m n p:ℕ)(cost:ℕ→ℕ)(row:Lane18)(z:Rule)(pack:Pack):Bool:=
 decide (gc=pack.v.g∧pack.v.m≤2*pack.v.a) && SpireLedger19.test dep pack.o row b u gc pack.v.cut pack.v.a pack.v.w pack.v.l pack.v.e p &&
  pack.v.check b u i j m n r pack.o.cap cost z
theorem buy(h:Slide19.Info 2 1 u b u N p row)(pack:Pack)
  (ht:check dep b u gc r i j m n p cost row z pack=true):Window dep b u gc N r i j m n cost z:=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨heq,hm₀⟩,hpay⟩,ht⟩:=ht
 subst gc
 have hv:=PriceRow.funded ht hf hh hl hr hm hn hd hg
 exact⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,_,hpay,hm₀,hv⟩,he.1,he.2.2⟩
theorem Window.joinL(h₁:Window dep b u gc N r i k m n cost z)(h₂:Window dep b u gc N r (k+1) j m n cost z):
  Window dep b u gc N r i j m n cost z:=by
 intro L h x s U hf hh hl hr hm hn hd hg
 by_cases h₀:L≤k
 · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
 exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg
def Stock(dep:ℕ){k:Type} [Field k](ρ:K →+* k)(fam:Family)(b u W L h s g₀:ℕ):Prop:=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧Mark ρ fam χ n ∧
  Gable19.SpirePlan dep b u g₀ W L h n s (∑i,χ i) r id
def Low(dep b u W i j:ℕ):Prop:=
 ∀(k E:Type) [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  (ρ:K →+* k)(fam:Family)(F H:Form k)(h:ℕ)(μ:I→ℕ),
  Atom F H→Fits fam 132178→H.totalDegree=b→Raw.index H=u →
  (∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
  924≤h→h≤1107→i≤altitude (131071+h) H→altitude (131071+h) H≤j →
  Stock dep ρ fam b u W (altitude (131071+h) H) h (∑i,μ i) (YClip18.excess H)
theorem naked(p:∀gc≤u,Window dep b u gc W 0 i j 0 0 id ⟨1,0,0,262144*(b+u),0,0⟩):
  Low dep b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 have hsum: ∑r,μ r≤262144*(b+u):=by
  calc
   _≤ ∑_r:I,(b+u):=sum_le_sum fun r _=>
    (contact_bound ha (hm r).divides).trans (by omega)
   _=_:=by rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
 refine⟨0,0,fun _=>0,fun _=>le_rfl,unmarked ρ fam,?_⟩
 apply p _ ((YClip18.excess_le H).trans_eq hu) _ _ _ _ _ hs ht hi hj le_rfl le_rfl
 · rw[←hb]
   exact altitude_degree _ ha.prime.ne_zero
 simp[Rule.Holds,hsum]
theorem conclude{price:ℕ}(hu₁:u≤17)(hb₁:b≤42)
  (cost:j≤10000000)(hs:2≤15)(hs':15≤96)(hp:price≠0)
  {extra steps limit:ℕ}(ticket:Ticket18 (15+1) 15 1 price extra steps limit)
  (hc:StemPass19.Low dep 15 price b u (1000000000000*q) (131995*b) j)
  (hf₀:Low dep b u (1000000000000*q) (131995*b) j):
  RidgePass19.Item dep b u q j:=by
 intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj _ _ hdeg hdep
 subst b u
 choose μ hh using fun i=>precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
 have hi:=(Nat.mul_le_mul_right H.totalDegree
  (show 131995≤131071+D.natDegree by have:=τ.floor;omega)).trans
  (altitude_degree _ hr.toAtom.prime.ne_zero)
 have ub:P.degreeOf 3≤5:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have hc:WeightCap Fin.val (Raw.index H) P:=Finset.sup_le_iff.mp hr.full.index.le
  have h₀:Contact.ord x≤Raw.index H:=hc x hx
  rw[Contact.ord_eq] at h₀
  omega
 by_cases he:Stem19.Small k φ δ 15
 · obtain⟨r,n,χ,hχ,hmark,hpay⟩:=hc k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
    hh τ.floor τ.tight hi hj
   rw[StemPass19.Payment,if_neg hp] at hpay
   exact stem_solo hs hs' ticket he fit τ hr g hφ hf hd hdeg ub hdep hb₁ (by have:=hr.full.low;omega)
    hh hχ hmark hpay (cost.trans (by decide)) hj
 obtain⟨r,n,χ,hχ,hmark,hpay⟩:=hf₀ k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
  hh τ.floor τ.tight hi hj
 exact Gable19.spire_solo (cost:=id) he hu₁ τ hr g hφ hf hd (Nat.lt_of_lt_of_le (by decide:0<3) hdeg) ub hdep hb₁ (by have:=hr.full.low;omega)
  hh hχ hmark hpay cost hj
variable{f:Fare}
end Spire19
end Aster71.Contact
end
end
