import ProximityPrize.SubmissionLower.YFast18
import ProximityPrize.SubmissionLower.HingeEdges
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Swell.YClip18
open Module MvPolynomial Contact Banner Census Koala73.Geometry Koala73.Loom Raw
open scoped Classical
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {j:ℕ}{xs:List Batch}
 {ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{H R:Form k}
 {S:Axis k}{D:Polynomial k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem Batch.rank_le{x:Batch}(hv:x.valid H.totalDegree (Raw.index H) (excess H))
  (hi:x.initial=true)(hp:principal φ (toE H))(hh:H≠0)(hb:H.totalDegree≤x.a)
  {U:Submodule E (Polynomial Φ)}
  (hU:0<x.trim→U≤Banner.palette x.l (clipped φ x.a x.w (x.a+x.w-x.trim))):
  finrank E U≤(x.l+1)*x.rank:=by
 obtain⟨_,_,_,hu,_,_,_,_,_,he⟩:=hv
 obtain⟨hy,ht,ha,hb',hr⟩:=he hi
 rw[←hr]
 exact initial_limit hp hh hb hu ht ha hb' (hU hy)
def Batch.ledger(x:Batch)(φ:MvPolynomial Coord E →ₐ[E] Φ)
  (pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(D:Polynomial k)(S:Axis k):=
 let d:=131071+D.natDegree
 let n:=limitAt d (altitude d H) x.block.depth x.block.scale+D.natDegree*x.a
 Ledger φ pin msg (fun i=>x.block.depth-x.block.scale*μ i) H D (S.swap x.l)
  x.l x.a x.w d n x.trim x.cap
end Aster71.Swell.YClip18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Swell.YClip18
open Finset Module MvPolynomial Contact Banner Census Koala73.Geometry Koala73.Loom Raw
open scoped Classical
local notation "Coord" => Fin 4
/-- At a retained order `level`, the surviving dimension is bounded by
`left`. The other two fields are the multiplicity threshold and the
exceptional degree charged for this particular row. -/
structure Step where
 level:ℕ
 left:ℕ
 k:ℕ
 exceptional:ℕ
def Step.price(i x:ℕ):List Step→ℕ
 | []=>0
 | z::zs=>(z.level-i)*x+Step.price z.level z.left zs
def Step.ordered(i:ℕ):List Step→Bool
 | []=>false
 | z::zs=>decide (i≤z.level) && (if zs.isEmpty then decide (z.left=0)
  else Step.ordered z.level zs)
private theorem Step.partition{i:ℕ}{zs:List Step}
  (ho:Step.ordered i zs=true)(x:ℕ):
  ∃z∈zs,i≤z.level∧z.left=0∧ ∃c:ℕ→ℕ,
   (∑r∈Ico i z.level,c r)=Step.price i x zs ∧
   ∀r∈Ico i z.level,c r=x∨ ∃s∈zs,s.level≤r∧c r=s.left:=by
 induction zs generalizing i x with
 | nil=>simp[Step.ordered] at ho
 | cons z zs ih=>
  rw[Step.ordered,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain⟨hi,ht⟩:=ho
  by_cases hn:zs=[]
  · subst zs
    simp only[List.isEmpty_nil,if_true,decide_eq_true_eq] at ht
    refine⟨z,List.mem_cons_self,hi,ht,(fun _=>x),?_,fun _ _=> .inl rfl⟩
    simp[Step.price,sum_const,Nat.card_Ico]
  have he:zs.isEmpty=false:=by simpa using hn
  rw[he] at ht
  obtain⟨z',hz',hj,h₀,c,hc,hcc⟩:=ih ht z.left
  let f:=fun r:ℕ=>if r<z.level then x else c r
  refine⟨z',List.mem_cons_of_mem _ hz',hi.trans hj,h₀,f,?_,?_⟩
  · have hleft:(∑r∈Ico i z.level,f r)=(z.level-i)*x:=by
     calc
      _= ∑_r∈Ico i z.level,x:=sum_congr rfl fun r hr=>if_pos (mem_Ico.mp hr).2
      _=_:=by simp[sum_const,Nat.card_Ico]
    have hright:(∑r∈Ico z.level z'.level,f r)=∑r∈Ico z.level z'.level,c r:=
     sum_congr rfl fun r hr=>if_neg (not_lt_of_ge (mem_Ico.mp hr).1)
    rw[←sum_Ico_consecutive f hi hj,hleft,hright,hc,Step.price]
  intro r hr
  unfold f
  split
  · exact .inl rfl
  next h=>
   have h':=le_of_not_gt h
   rcases hcc r (mem_Ico.mpr ⟨h',(mem_Ico.mp hr).2⟩) with he|⟨s,hs,hq,he⟩
   · exact .inr ⟨z,List.mem_cons_self,h',he⟩
   exact .inr ⟨s,List.mem_cons_of_mem _ hs,hq,he⟩
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {a w l d n y c start:ℕ}{steps:List Step}
 {ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{H:Form k}
 {π:Labels k →ₗ[k] Labels k}{D:Polynomial k}
local notation "tower" => towerSpace φ pin msg μ H D π l a w d n
local notation "full" => roof φ l a w (w+1)
/-- It suffices to certify the initial rank and each listed order. The final
rank zero discharges the stopping condition of the physical ledger. -/
theorem Ledger.of_steps(ho:Step.ordered 0 steps=true)
  (hc:Step.price 0 start steps≤(l+1)*c)
  (hi:∀U:Submodule E (Polynomial Φ),U≤full →
   (0<y→U≤Banner.palette l (clipped φ a w (a+w-y)))→finrank E U≤ start)
  (hs:∀z∈steps, ∀U:Submodule E (Polynomial Φ),
   U≤tower z.level→U≤full→finrank E U≤z.left):
  Ledger φ pin msg μ H D π l a w d n y c:=by
 obtain⟨last,hl,_,hz,bill,hbill,hpart⟩:=Step.partition ho start
 rw[←range_eq_Ico] at hbill hpart
 refine⟨last.level,bill,hbill.le.trans hc,?_,?_⟩
 · intro r hr U huv hur hu
   rcases hpart r (mem_range.mpr hr) with he|⟨z,hz,hl,he⟩
   · rw[he]
     exact hi U hur hu
   rw[he]
   exact hs z hz U (huv.trans (slower hl)) hur
 let U:=tower last.level⊓full
 letI:Module.Finite E U:=Submodule.finiteDimensional_of_le (show U≤full from inf_le_right)
 have hzero:=hs last hl U inf_le_left inf_le_right
 have he:U=⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hzero.trans hz.le))
 intro P ht hr
 have hm:P∈U:=⟨ht,hr⟩
 rw[he,Submodule.mem_bot] at hm
 exact hm
variable{F:MvPolynomial Coord E}
theorem full_limit(hp:principal φ F)(hh:F≠0)(hb:F.totalDegree≤a)(hu:idx F≤w)
  (ha:w≤a)(hw:w-idx F≤a-F.totalDegree){U:Submodule E (Polynomial Φ)}(hU:U≤full):
  finrank E U≤(l+1)*(Biv.massFast a w-Biv.massFast (a-F.totalDegree) (w-idx F)):=by
 have he:=tail_rank_sum hp hh hb hu (w+1)
 have hs:=width_bound F
 have hg:=strip_mono (a-F.totalDegree) (w-idx F)
  (show w-idx F+1≤w+1-width F by omega)
 rw[strip_all hw] at hg
 rw[strip_all ha] at he
 refine(Submodule.finrank_mono hU).trans ?_
 rw[roof,palette_dim]
 exact Nat.mul_le_mul_left _ (by omega)
def Batch.initialRank(b u:ℕ)(x:Batch):=
 (x.l+1)*(if x.initial then x.rank else Biv.massFast x.a x.w-Biv.massFast (x.a-b) (x.w-u))
def Batch.towerAt(x:Batch)(φ:MvPolynomial Coord E →ₐ[E] Φ)
  (pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(D:Polynomial k)(S:Axis k):=
 let d:=131071+D.natDegree
 let n:=limitAt d (altitude d H) x.block.depth x.block.scale+D.natDegree*x.a
 towerSpace φ pin msg (fun i=>x.block.depth-x.block.scale*μ i) H D (S.swap x.l)
  x.l x.a x.w d n
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
/-- Each node can use its own rank argument, including the ordinary
tail cut, the asymmetric cut, or an exceptional-factor charge. -/
theorem Batch.ledger_of_steps{x:Batch}{S:Axis k}
  (hv:x.valid H.totalDegree (Raw.index H) (excess H))
  (hp:principal φ (toE H))(hh:H≠0)(hb:H.totalDegree≤x.a)
  (ho:Step.ordered 0 steps=true)
  (hc:Step.price 0 (x.initialRank H.totalDegree (Raw.index H)) steps≤(x.l+1)*x.cap)
  (hs:∀z∈steps, ∀U:Submodule E (Polynomial Φ),
   U≤x.towerAt φ pin msg μ H D S z.level→U≤roof φ x.l x.a x.w (x.w+1) →
   finrank E U≤z.left):
  x.ledger φ pin msg μ H D S:=by
 refine Ledger.of_steps ho hc ?_ hs
 intro U hU hV
 unfold Batch.initialRank
 split
 next hi=>exact x.rank_le hv hi hp hh hb hV
 obtain⟨_,_,ha,hu,hw,_⟩:=hv
 have h:=full_limit hp (Raw.base_ne hh) ((Raw.base_degree _).le.trans hb)
  ((Raw.base_index _).le.trans hu) ha (by rw[Raw.base_index,Raw.base_degree];exact hw) hU
 simpa only[Raw.base_index,Raw.base_degree] using h
end Aster71.Swell.YClip18
end
end
