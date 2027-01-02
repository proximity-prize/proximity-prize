-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart114
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Artinian.Algebra
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_Fast042
section Merged_Numeric2Aux
set_option autoImplicit true
section
namespace CJ0
noncomputable section
open Polynomial Code LinearCode CoreDefinitions ToyProblem ProximityPrize.Benchmark
open ieN.ieL (A16 R16 lEx ie2 flatten flatten_injective lEs lEr)
open ieN.ieF
open scoped NNReal
theorem lGG{A cap}(hlist:ieM A cap)(w:Node→K)(P:Finset (Node→K))
  (hP:∀f∈P,f∈lEx∧A≤ ieO f w):P.card≤cap:=by
 classical
 have:NeZero (k:ℕ):=⟨by decide⟩
 choose poly hdegree heval using fun f:P↦
  ReedSolomon.mem_code_iff_eval_of_ne_zero.mp (hP f.val f.property).1
 have hinj:Function.Injective poly:=by
  intro f g hfg
  apply Subtype.ext
  funext i
  calc
   f.val i=(poly f).eval (IRSProfile.domain i):=(heval f i).symm
   _=(poly g).eval (IRSProfile.domain i):=by rw[hfg]
   _=g.val i:=heval g i
 let dTe:Finset (Polynomial K):=Finset.univ.image poly
 have hpolyscard:dTe.card=P.card:=by
  dsimp[dTe]
  rw[Finset.card_image_of_injective _ hinj]
  simp
 have hpolys:(dTe:Set (Polynomial K)) ⊆
   close A w:=by
  intro q hq
  obtain⟨f,_hf,rfl⟩:=Finset.mem_image.mp hq
  refine⟨?_, ?_⟩
  · have hd:(poly f).natDegree<k:=hdegree f
    exact(Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hd)
  · refine(hP f.val f.property).2.trans (Finset.card_le_card ?_)
    intro i hi
    apply(ReedSolomon.mem_polynomialAgreementSet node w (poly f) i).mpr
    have hfw:f.val i=w i:=by
     simpa only[Finset.mem_filter,Finset.mem_univ,true_and] using hi
    exact(heval f i).trans hfw
 obtain⟨hfinite,hbound⟩:=hlist w
 have hcount:=(Set.ncard_le_ncard hpolys hfinite).trans hbound
 have hcount':dTe.card≤cap:=by simpa only[Set.ncard_coe_finset] using hcount
 rwa[hpolyscard] at hcount'
theorem lGI{A cap}(hlist:ieM A cap)
  (hroom:(cap+1)^2≤Fintype.card K)(w:Node→ A16)(P:Finset (Node→ A16))
  (hP:∀f∈P,f∈ie2∧A≤ ieO f w):P.card≤cap:=by
 classical
 let flattened:=P.image flatten
 have hflat:∀f∈flattened,
   (∀r:R16,(fun i↦f i r)∈lEx) ∧
    A≤ ieO f (flatten w):=by
  intro f hf
  obtain⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
  obtain⟨hcode,hagree⟩:=hP g hg
  exact⟨lEs g hcode,hagree.trans (lEr g w)⟩
 have hcount:=kXt lEx A cap hroom
  (lGG hlist) (flatten w) flattened hflat
 have hcard:flattened.card=P.card:=Finset.card_image_of_injective P flatten_injective
 rwa[hcard] at hcount
theorem ie3{A cap}(hlist:ieM A cap)
  (hroom:(cap+1)^2≤Fintype.card K)(radius:ℝ)
  (hcut:∀f w:Node→ A16,(δᵣ(w,f):ℝ)≤radius→ A≤ ieO f w):
  Code.Lambda (ie2:Set (Node→ A16)) radius≤(cap:ℕ∞):=by
 classical
 apply Code.Lambda_le_iff_forall_encard_le.mpr
 intro w
 have hfinite:(Code.closeCodewordsRel (ie2:Set (Node→ A16)) w radius).Finite:=
  Set.toFinite _
 have hcard:hfinite.toFinset.card≤cap:=by
  apply lGI hlist hroom w hfinite.toFinset
  intro f hf
  obtain⟨hcode,hclose⟩:=Code.mem_closeCodewordsRel_iff.mp (hfinite.mem_toFinset.mp hf)
  exact⟨hcode,hcut f w hclose⟩
 calc
  (Code.closeCodewordsRel (ie2:Set (Node→ A16)) w radius).encard =
    (hfinite.toFinset.card:ℕ∞):=hfinite.encard_eq_coe_toFinset_card
  _≤(cap:ℕ∞):=by exact_mod_cast hcard
end
end CJ0
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace P1
noncomputable section
open Polynomial Matrix CoreDefinitions Code ieG ProximityPrize.Benchmark
open scoped BigOperators NNReal
export P0 (K I dNw node p k twist lEz)
structure ieE(A:ℕ) (u:dNw) (γ:K) where
 support:Finset I
 decoder:(Polynomial K)
 lGs:A≤ support.card
 degree:decoder.degree<k
 akt:∀i∈support,decoder.eval (node i)=u 0 i+γ*u 1 i
 lGC:¬ (kW0 node (u 0) k support∧kW0 node (u 1) k support)
structure lGq(maxHeight:ℕ) (u:dNw) (deleted:Finset I) where
 shift:K
 pencil₀:(Polynomial K)
 pencil₁:(Polynomial K)
 pencil₀_degree:pencil₀.degree<k
 pencil₁_degree:pencil₁.degree<k
 E:(Polynomial K)
 factor:(Polynomial K)
 Q:(Polynomial K)
 A₀:(Polynomial K)
 A₁:(Polynomial K)
 word:I→K
 lGL:∀i,twist (word i)=word i
 lGK:∀i∈deleted,word i=0
 lGl:E.Monic
 lGm:∀i,E.eval (node i)≠0
 lGx:∀i∉deleted,factor.eval (node i)≠0
 lGw:IsCoprime E factor
 lGD:Q.degree<E.degree
 lGE:IsCoprime Q E
 lGr:IsCoprime E (E.map twist)
 lGu:IsCoprime A₀ A₁
 lGy:IsCoprime A₀ E
 lGB:E.natDegree+lEz A₀ A₁≤ maxHeight
 lGz:∀i∉deleted,
  E.eval (node i)*(u 0 i+shift*u 1 i-pencil₀.eval (node i)) =
   factor.eval (node i)*A₀.eval (node i)*word i
 lGH:∀i∉deleted,
  E.eval (node i)*(u 1 i-pencil₁.eval (node i)) =
   Q.eval (node i)+factor.eval (node i)*A₁.eval (node i)*word i
def lGq.gfZ{h u deleted}(M:lGq h u deleted):ℤ:=
 (M.E.natDegree:ℤ)-M.factor.natDegree-lEz M.A₀ M.A₁
def lGq.label{h u deleted}(M:lGq h u deleted)(γ:K):K:=
 γ-M.shift
def lGq.lGt{h u deleted}(M:lGq h u deleted)(γ:K):(Polynomial K):=
 M.A₀+Polynomial.C (M.label γ)*M.A₁
def lGq.decoder{h u deleted}(M:lGq h u deleted){A:ℕ}{γ:K}
  (B:ieE A u γ):(Polynomial K):=
 B.decoder-M.pencil₀-Polynomial.C (M.label γ)*M.pencil₁
structure lGp{A h:ℕ} {u deleted} (M:lGq h u deleted) (γ:K) (S:(Polynomial K)) where
 bad:ieE A u γ
 lGv:Disjoint bad.support deleted
 avK:S.map twist=S
 ggZ:S=0∨(S.natDegree:ℤ)≤(k:ℤ)-1+M.gfZ
 gg0:∀i∈bad.support,S.eval (node i)=M.word i
 lGF:IsCoprime (M.lGt γ) M.E
 identity:M.E*M.decoder bad-Polynomial.C (M.label γ)*M.Q =
  M.factor*M.lGt γ*S
structure lGn(A:ℕ) {h:ℕ} {u deleted} (M:lGq h u deleted) (Γ:Finset K) where
 scalar:K→(Polynomial K)
 aqL:∀γ∈Γ,lGp (A:=A) M γ (scalar γ)
 distinct:Set.InjOn scalar (Γ:Set K)
end
end P1
end
end Merged_Numeric2Aux
section Merged_Pack_K1_14_3Split
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
namespace lER
noncomputable section
open K1 a6C Polynomial
open scoped BigOperators Classical
def c7:Prop:=
 ∀qs:Finset hEX,qs.Nonempty→(∀q∈qs,Parent q) →
  ∃f:Equation,lE2 qs f
end
end lER
end
end Merged_Pack_K1_14_3Split
section Merged_Fast035
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
namespace lGo
noncomputable section
open K1 a6C lER lES Polynomial
open scoped BigOperators
def lGA(g:lEC):Jet:=
 C (lFN (lFf g)) +
  (Polynomial.X (R:=Equation))*C (lFN g.derivative)
end
end lGo
end
end Merged_Fast035
end Merged_Fast042
section Merged_Pack_K1_14_3_2_7Proof
section Merged_Pack_K1_14_2_1Arithmetic
set_option autoImplicit true
section
namespace lEP
open K1 a6C dHs Finset
theorem lGJ(a b:ℤ)(n:ℕ):
  2*(∑j∈range n,(a+b*(j:ℤ))) =
   n*(2*a+b*((n:ℤ)-1)):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  push_cast
  ring
end lEP
end
end Merged_Pack_K1_14_2_1Arithmetic
section Merged_Pack_K1_14_2_1Split
set_option autoImplicit true
section
set_option maxSynthPendingDepth 8
namespace lEP
noncomputable section
open K1 a6C dHs Polynomial Finset
def c1:Prop:=
 ∀(G P R:Jet) (U e:ℕ),
  Irreducible G→0<G.natDegree→lFd G →
  P≠0→G∣P→U<p →
  (∀j i,((P.coeff j).coeff i).totalDegree≤U) →
  (∀(i:Fin 2)(r:ℕ),r<e→G∣lF7 i r R) →
  G^e∣R
end
end lEP
end
end Merged_Pack_K1_14_2_1Split
end Merged_Pack_K1_14_3_2_7Proof
end
