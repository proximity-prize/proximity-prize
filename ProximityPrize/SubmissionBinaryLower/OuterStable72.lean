import ProximityPrize.SubmissionBinaryLower.OuterPair72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.Outer72
open Polynomial B6401ContactKerD B6402SeedCoordinates B6402MixedDegree
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
open B6407GradedShear
theorem shape {f:P} (sl:f.natDegree=1) (iv:contactDeriv f=0):
 derivative (cf f 1 4)=head f ∧ cf f 1 1=0 ∧ cf f 1 3=0:=by
 have e:=coeff_contactDeriv f 1
 rw[iv,coeff_zero,if_neg (by decide)] at e
 have a:=congrArg (fun p:Polynomial B=>p.coeff 4) e
 change (0:Polynomial B).coeff 4=(_+_:Polynomial B).coeff 4 at a
 rw[coeff_zero,coeff_add,coeff_dXBi,coeff_derivative] at a
 have e2:=coeff_contactDeriv f 2
 rw[iv,coeff_zero,if_neg (by decide),coeff_eq_zero_of_natDegree_lt (by omega: f.natDegree<2)] at e2
 have t (i:ℕ):(f.coeff 1).coeff (i+1)*(i+1:B)=0:=by
  have u:=congrArg (fun p:Polynomial B=>p.coeff i) e2.symm
  change (_+_:Polynomial B).coeff i=(0:Polynomial B).coeff i at u
  simpa only [coeff_add,coeff_dXBi,coeff_zero,map_zero,zero_add,show 2-1=1 by rfl,coeff_derivative] using u
 have two:(2:B)=0:=CharTwo.two_eq_zero
 have four:(4:B)=0:=by linear_combination 2*two
 refine ⟨?_,?_,?_⟩
 ·rw[show ((4:ℕ):B)=0 by simpa using four,zero_add,mul_one] at a
  change derivative ((f.coeff 1).coeff 4)=(f.coeff 0).coeff (4+1)
  have u:=eq_neg_of_add_eq_zero_left a.symm
  simpa [CharTwo.neg_eq] using u
 ·simpa [cf] using t 0
 ·simpa [cf,two] using t 2

theorem degree {f:P} (fw:wdeg 1048575 f≤5664000)
 (i:ℕ) (hi:i≤4) (quartic:(f.coeff 1).natDegree=4):
 (cf f 1 i).natDegree+i*1048575+1048574≤5664000:=by
 by_cases ne:cf f 1 i=0
 ·rw[ne,natDegree_zero];omega
 exact (wdeg_le_iff _ _ _).mp fw 1 i (cf f 1 i).natDegree (by change (cf f 1 i).coeff _≠0;rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr ne)

variable {I:Type} [Fintype I]
def nodes (x:I→K):A:=∏i:I,(X-C (x i))
def Caught (x:I→K) (f:P) (h:B) (z:K):Prop:=
 ∀ l:A→+*AlgebraicClosure K,l (nodes x)≠0 → l (atSeed (head f) z)≠0 →
 l (atSeed (cf f 1 4) z)=0→l (atSeed (cf f 1 2) z)=0→l (atSeed (cf f 1 0) z)=0→l (atSeed h z)=0
theorem grid_peak (x:I→K):peak ((nodes x).map C) 0:=by
 intro i;rw[coeff_map,natDegree_C]
theorem peak.prod {a b:B} {H:ℕ} (pa:peak a H) (pb:peak b 0) (an:a≠0) (bn:b≠0):peak (a*b) H:=by
 have u:seedDegree a≤H:=(seedDegree_le ..).mpr pa
 have v:seedDegree b≤0:=(seedDegree_le ..).mpr pb
 apply (seedDegree_le ..).mp
 rw[seedDegree_mul an bn];omega

theorem stable {f:P} {q:ℕ} (x:I→K) (sz:Fintype.card I=2097152)
 (fn:f≠0) (sl:f.natDegree=1) (iv:contactDeriv f=0) (qu:(f.coeff 1).natDegree=4)
 (fw:wdeg 1048575 f≤5664000) (ht:mixed q f≤42*q):
 ∃ (h:B) (E:Finset K),Gate f h (mixed q f) ∧ h.natDegree≤421126 ∧
   E.card≤470000000*q ∧ ∀z∉E,Clear x f h z ∧ Caught x f h z:=by
 by_cases tn:head f=0
 ·refine ⟨1,∅,⟨one_ne_zero,?_,fun _=>one_dvd _,Or.inl rfl⟩,by simp,by simp,?_⟩
  ·intro i;simp [coeff_one];split<;>simp
  intro z hz
  refine ⟨⟨by simp[atSeed],by simp[atSeed],by simp[atSeed,isCoprime_one_left],fun i=>by simp[atSeed,isCoprime_one_left]⟩,?_⟩
  intro l _ hl;simp [tn,atSeed] at hl
 let a:=cf f 1 4
 let b:=cf f 1 2
 let c:=cf f 1 0
 let d:=head f*((nodes x).map C)
 have pc (r y:ℕ):peak (cf f r y) (mixed q f):=by
  intro i
  by_cases hn:(cf f r y).coeff i=0
  ·simp[hn]
  exact (Nat.le_add_right _ _).trans ((mixed_le_iff q _ f).mp le_rfl r y i hn)
 have an:a≠0:=by
  unfold a cf
  rw[←qu,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  rw[←sl,coeff_natDegree];exact leadingCoeff_ne_zero.mpr fn
 have ad:a.natDegree≤421126:=by have u:=degree fw 4 (by decide) qu;unfold a;omega
 have bd:b.natDegree≤2518276:=by have u:=degree fw 2 (by decide) qu;unfold b;omega
 have cd:c.natDegree≤4615426:=by have u:=degree fw 0 (by decide) qu;unfold c;omega
 have sh:=shape sl iv
 have hd:(head f).natDegree≤421126:=by
  rw[←sh.1];exact (natDegree_derivative_le a).trans ((Nat.sub_le ..).trans ad)
 have xn:nodes x≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have xd:(nodes x).natDegree=2097152:=by
  unfold nodes;rw[natDegree_prod _ _ (fun i _=>X_sub_C_ne_zero (x i))];simp[sz]
 have mn:(nodes x).map C≠(0:B):=(Polynomial.map_ne_zero_iff C_injective).mpr xn
 have dn:d≠0:=mul_ne_zero tn mn
 have dd:d.natDegree≤2518278:=by
  refine natDegree_mul_le.trans ?_
  have l:((nodes x).map C:B).natDegree≤(nodes x).natDegree:=natDegree_map_le
  omega
 have pd:peak d (mixed q f):=(pc 0 5).prod (grid_peak x) tn mn
 obtain ⟨j,E,jn,ja,jb,ec,je⟩:=pair (b:=b) an (pc 1 4) (pc 1 2)
 have pj:peak j (mixed q f):=(pc 1 4).dvd an ja
 obtain ⟨g,F,gn,gj,gc,fc,ge⟩:=pair (b:=c) jn pj (pc 1 0)
 obtain ⟨h,hn,hg,cp,he⟩:=leave (d:=d) gn
 have ha:=hg.trans (gj.trans ja)
 have ph:peak h (mixed q f):=(pc 1 4).dvd an ha
 have de:= (natDegree_le_of_dvd ha an).trans ad
 obtain ⟨G,uc,u⟩:=rel_good hn dn ph pd cp
 refine ⟨h,E∪(F∪G),⟨hn,ph,?_,Or.inr tn⟩,de,?_,?_⟩
 ·intro y
  by_cases e:4<y
  ·unfold cf;rw[coeff_eq_zero_of_natDegree_lt (qu.trans_lt e)];exact dvd_zero _
  interval_cases y
  ·exact hg.trans gc
  ·rw[sh.2.1];exact dvd_zero _
  ·exact hg.trans (gj.trans jb)
  ·rw[sh.2.2];exact dvd_zero _
  exact ha
 ·have jd:=(natDegree_le_of_dvd ja an).trans ad
  have v:=Nat.mul_le_mul_right (mixed q f) (Nat.add_le_add_left (Nat.add_le_add ad bd) 2)
  have v':=Nat.mul_le_mul_right (mixed q f) (Nat.add_le_add_left (Nat.add_le_add jd cd) 2)
  have v'':=Nat.mul_le_mul_right (mixed q f) (Nat.add_le_add_left (Nat.add_le_add de dd) 2)
  have s1:=Finset.card_union_le E (F∪G);have s2:=Finset.card_union_le F G
  rw[add_comm _ 2] at ec fc uc
  omega
 intro z hz
 simp only[Finset.mem_union,not_or] at hz
 obtain ⟨n,r,s⟩:=u z hz.2.2
 have eq:atSeed d z=atSeed (head f) z*nodes x:=by
  unfold d atSeed
  rw[Polynomial.map_mul,Polynomial.map_map]
  have p:(evalRingHom z).comp (C:K→+*A)=RingHom.id K:=by ext;simp
  rw[p,Polynomial.map_id]
 rw[eq] at s
 refine ⟨⟨n,r,s.of_mul_right_left,?_⟩,?_⟩
 ·intro i
  have di:X-C (x i)∣nodes x:=Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨t,dt⟩:=di;have cp:=s.of_mul_right_right;rw[dt] at cp;exact cp.of_mul_right_left
 intro l lo hl ra rb rc
 apply he z l
 ·rw[eq,map_mul];exact mul_ne_zero hl lo
 exact ge z hz.2.1 l (je z hz.1 l ra rb) rc
end
end ProximityPrize.SubmissionBinaryLower.Outer72
