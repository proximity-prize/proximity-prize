import ProximityPrize.SubmissionLower.StationaryFast
import ProximityPrize.SubmissionLower.EntryMinorTable
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Contact.JointSeed.Coupled
open MvPolynomial Finset Module Koala73.Geometry
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {F G Q:MvPolynomial Coord E}{x:Coord→E}{w:Coord→ℕ}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {a b c s v l m n:ℕ}
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
def run(d:Derivation ℤ E E)(F G Q:MvPolynomial Coord E):Motion E Coord where
 D:=G
 R:=dr d 1 (after 3) G+24*Q
 v:=Fourth.dir F G
 value:=0

theorem small (d:Derivation ℤ E E) (hG:WeightCap w a G)
  (hF:WeightCap w (w 3+b) F) (hQ:WeightCap w b Q) (hab:a≤b) (h:b≤c)
  (hc:w 0≤c)
  (hw : ∀ i,WeightCap w (w i+(b-a)) (after 3 i:MvPolynomial Coord E)) :
  (run d F G Q).Small w c:=by
 have hd (i):WeightCap w (w i+b) (Fourth.dir F G i):=by
  unfold Fourth.dir
  split
  · subst i
    simpa only [zero_add,map_ofNat] using ((WeightCap.const (w:=w) (24:E)).mul hF)
  exact (hG.mul (hw i)).mono (by omega)
 have he:=dr_cap d 1 (after 3) (WeightCap.one.mono (Nat.zero_le (b-a))) hw hG
 have hq:WeightCap w b (24*Q):=by
  simpa only [zero_add,map_ofNat] using ((WeightCap.const (w:=w) (24:E)).mul hQ)
 exact ⟨hG.mono (by omega),((he.mono (by omega:a+(b-a)≤b)).add hq).mono h,
  fun i => (hd i).mono (by omega),hc⟩

theorem rate(h:Aligned d x 3)
  (hq:24*eval x Q=eval x (pderiv 3 G)*d (x 3)):
  eval x (dr d 1 (after 3) G+24*Q)=d (eval x G):=by
 let W:Coord→MvPolynomial Coord E:=fun i=>
  after 3 i+if i=3 then C (d (x 3)) else 0
 have hv (i:Coord):eval x (W i)=eval x 1*d (x i):=by
  by_cases hi:i=3
  · subst i
    simp[W,after]
  have hh:=h.trimmed i hi
  rw[freeze_full] at hh
  simp only[W,if_neg hi,add_zero,hh,map_one,one_mul]
 have he:dr d 1 W G=dr d 1 (after 3) G+C (d (x 3))*pderiv 3 G:=by
  rw[dr_apply,dr_apply]
  simp only[W,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,if_true,add_assoc]
 have hd:=dr_eval d 1 W x hv G
 rw[he,map_add,map_mul,eval_C,map_one,one_mul] at hd
 rw[map_add,map_mul,map_ofNat,hq,mul_comm]
 exact hd

theorem regular(h:Aligned d x 3)(hn:eval x G≠0)
  (he:24*eval x F=eval x G*d (x 3))
  (hq:24*eval x Q=eval x (pderiv 3 G)*d (x 3)):
  (run d F G Q).Regular d x:=by
 refine⟨hn,rate h hq,?_⟩
 intro i
 change eval x (Fourth.dir F G i)=eval x G*d (x i)
 unfold Fourth.dir
 split
 · subst i
   rw[eval_mul,map_ofNat,he]
 rename_i hi
 have hh:=h.trimmed i hi
 rw[freeze_full] at hh
 rw[eval_mul,hh]

structure Bounds(F G Q:MvPolynomial Coord E):Prop where
 first:WeightCap (fun _=>1) 292 F
 next:WeightCap Fin.val 128 F
 lead:WeightCap (fun _=>1) 291 G
 endCap:WeightCap Fin.val 125 G
 rise:WeightCap (fun _=>1) 291 Q
 riseCap:WeightCap Fin.val 125 Q

theorem Bounds.one(h:Bounds F G Q)(d:Derivation ℤ E E)(hb:291≤ s):
  (run d F G Q).Small (fun _=>1) s:=
 small d (a:=291) (b:=291) h.lead h.first h.rise le_rfl hb (by omega) (after_one 3)

theorem Bounds.idx(h:Bounds F G Q)(d:Derivation ℤ E E)(hb:126≤v):
  (run d F G Q).Small Fin.val v:=
 small d (a:=125) (b:=126) h.endCap (h.next.mono (by decide))
  (h.riseCap.mono (by decide)) (by decide) hb
  ((show(0:Coord).val≤126 by decide).trans hb) (after_index 3)

theorem Bounds.stream(h:Bounds F G Q)(hj:JetData f ι u d j T 3 n)
  (hc:Speeds B l s v)(hs:291≤ s)(hv:126≤v)
  (hn:∀z∈T,eval (j z) G≠0)
  (he:∀z∈T,24*eval (j z) F=eval (j z) G*d (j z 3))
  (hq:∀z∈T,24*eval (j z) Q=eval (j z) (pderiv 3 G)*d (j z 3)):
  OnCurve f ι u j T B l n (run d F G Q).D ((run d F G Q).flow d):=
 (run d F G Q).onCurve (d:=d) (fun z hz=>regular (hj.aligned z hz) (hn z hz) (he z hz) (hq z hz))
  hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj hc.pos
  (by rw[hc.first];exact h.one d hs) (by rw[hc.second];exact h.idx d hv)
  hc.horizontal hc.vertical

end Aster71.Contact.JointSeed.Coupled
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000

noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Aster71.Tests Aster71.Contact Aster71.Contact.JointSeed
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H D D':MvPolynomial Coord E}{b u m:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}
 {U:K→E}
def CanMove(U:K→E)(y:K→ Coord→E)(T:Finset K)
  (D:MvPolynomial Coord E):Prop:=
 D∈flat.frame E 291 125 ∧
 ∃A∈flat.frame E 292 129, ∃B∈flat.frame E 291 126,
  ∀z∈T,eval (y z) A=eval (y z) D*U z ∧
   eval (y z) B=eval (y z) (pderiv 3 D)*U z

def movingAt(U:K→E)(y:K→ Coord→E)(T:Finset K)(z:K):Prop:=
 ∃D,CanMove U y T D∧eval (y z) D≠0

theorem CanMove.mix(h:CanMove U y T D)(h':CanMove U y T D')(c:E):
  CanMove U y T (D+MvPolynomial.C c*D'):=by
 have hs {r s:ℕ} {P P':MvPolynomial Coord E} (hp:P∈flat.frame E r s)
   (hp':P'∈flat.frame E r s):P+MvPolynomial.C c*P'∈flat.frame E r s:=
  flat.mem_frame.mpr
   ⟨(flat.mem_frame.mp hp).1.add ((flat.mem_frame.mp hp').1.scal _),
    (flat.mem_frame.mp hp).2.add ((flat.mem_frame.mp hp').2.scal _)⟩
 obtain⟨hd,A,ha,B,hb,he⟩:=h
 obtain⟨hd',A',ha',B',hb',he'⟩:=h'
 refine⟨hs hd hd',_,hs ha ha',_,hs hb hb',?_⟩
 intro z hz
 simp only[map_add,pderiv_C_mul,eval_add,eval_mul,eval_C,(he z hz).1,(he z hz).2,
  (he' z hz).1,(he' z hz).2,add_mul,mul_assoc,true_and]

theorem CanMove.maximal[Infinite E](U:K→E)(y:K→ Coord→E)(T S:Finset K)
  (hs:S⊆T):∃D,CanMove U y T D ∧
   ∀z∈S,movingAt U y T z→eval (y z) D≠0:=by
 induction S using Finset.induction_on with
 | empty=>
  refine⟨0,⟨Submodule.zero_mem _,0,Submodule.zero_mem _,0,Submodule.zero_mem _,?_⟩,by simp⟩
  exact fun z _=>by simp
 | @insert z S hz ih=>
  obtain⟨D,h,hreg⟩:=ih ((subset_insert _ _).trans hs)
  by_cases he:movingAt U y T z
  · obtain⟨D',hm,hn⟩:=he
    obtain⟨c,hc⟩:=Infinite.exists_notMem_finset
     (T.image (fun i=> -eval (y i) D/eval (y i) D'))
    refine⟨_,h.mix hm c,?_⟩
    intro i hi hvis
    rw[eval_add,eval_mul,eval_C]
    by_cases hx:eval (y i) D'=0
    · rw[hx,mul_zero,add_zero]
      exact hreg _ ((mem_insert.mp hi).resolve_left (fun hh=>hn (hh ▸ hx))) hvis
    intro hf
    apply hc
    refine mem_image.mpr ⟨i,hs hi,?_⟩
    exact(eq_div_iff hx).mpr (by linear_combination hf) |>.symm
  refine⟨_,h,?_⟩
  intro i hi hvis
  exact hreg _ ((mem_insert.mp hi).resolve_left (fun hh=>he (hh ▸ hvis))) hvis

variable[Infinite E][CharP E 2130706433]


end Aster71.Layers
end
