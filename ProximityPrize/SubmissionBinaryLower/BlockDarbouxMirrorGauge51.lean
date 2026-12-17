import ProximityPrize.SubmissionBinaryLower.BlockDarbouxCellGarden51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxLocalTilt51
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthQuinticBase47
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxNativeFour51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMirror51
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51 
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL: Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
section
abbrev Patch51:=Planting L (ℕ×L[X]) (L×L)

def hit51 (D:KerD45Data) (P Q:K[X]) (v:L) :=
  decide (∃i:I,x i=v ∧ P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i))
def r51 (D:KerD45Data) (P Q:K[X]) (v:L) := Graph47.ord v (liftH D P Q)
def speed51 (D:KerD45Data) (P Q:K[X]) (B:ℕ) (v:L) :=
  rate51 (hit51 D P Q v) (mass51 D P Q B v) (r51 D P Q v) B
def weight51 (D:KerD45Data) (P Q:K[X]) (B:ℕ) (v:L) (plan:Bool) :=
  Darboux51.Sections51.Grove.earned plan (hit51 D P Q v) (r51 D P Q v) (speed51 D P Q B v)
def area51 (S:KerD45Syzygy D) (i:I):ℕ :=
  (if D.k i=0 then 1706 else if D.k i=1 then 3412 else
    if D.k i=3 then 6392 else if i∈off S then 4160 else 3992)
def bounty51 (S:KerD45Syzygy D) (v:L):ℕ :=
  if e:∃i:I,x i=v then area51 S e.choose else 0
theorem bounty_grid (S:KerD45Syzygy D) (i:I):bounty51 S (x i)=area51 S i:=by
  unfold bounty51
  split
  · next e=>exact congrArg (area51 S) (x_inj (Exists.choose_spec e))
  · next h=>exact (h ⟨i,rfl⟩).elim

theorem hit_grid (D:KerD45Data) (P Q:K[X]) (i:I):
    hit51 D P Q (x i)=decide (P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i)):=by
  unfold hit51
  rw [decide_eq_decide]
  exact ⟨fun ⟨j,h,e⟩=>by rwa [←x_inj h],fun e=>⟨i,rfl,e⟩⟩

theorem hit_out (D:KerD45Data) (P Q:K[X]) {v:L} (out:¬∃i:I,x i=v):
    hit51 D P Q v=false:=by
  unfold hit51
  simp only [decide_eq_false_iff_not]
  exact fun ⟨i,h,_⟩=>out ⟨i,h⟩

theorem hit_galois (D:KerD45Data) (P Q:K[X]) (v:L) (σ:L≃ₐ[K]L):
    hit51 D P Q (σ v)=hit51 D P Q v:=by
   have e (i:I):x i=σ v ↔x i=v:=by
     have z:σ (x i)=x i:=σ.commutes _
     exact (show x i=σ v ↔ σ (x i)=σ v by rw [z]).trans σ.injective.eq_iff
   unfold hit51
   rw [decide_eq_decide]
   exact ⟨fun ⟨i,h,k⟩=>⟨i,(e i).mp h,k⟩,fun ⟨i,h,k⟩=>⟨i,(e i).mpr h,k⟩⟩
end
section
variable {d: Hasse (FractionRing K[X])} (N:Native (F:=K) d)
abbrev Draw51 (dL:Hasse (FractionRing L[X])) :=
  ∀{g:Curve L} {cap:ℕ} {h f:BiPoly L} (a:Scene g cap h f) (grid:Bool) (n:ℕ)
  (off:Bool) (S:Finset (g.Sect cap)),Scene.inputs g grid n off→ Rack.contract a grid n off dL S

theorem loc_plane (D:KerD45Data) (v:L):
    Plane51 ((h D).map (shifted v)) ((f D).map (shifted v)):=by
   have native:=nativePlane51 D
   refine movePlane v ⟨?_,?_,?_⟩
   · rw [h,derivative_map,native.hy,Polynomial.map_zero]
   · rw [f,←mapDx,native.fx,Polynomial.map_zero]
   · rw [f,h,derivative_map,native.fy,mapDx]

include N NL in
theorem loc_graph (D:KerD45Data) (v:L) (u:FractionRing K[X])
    (e:eval₂RingHom φ u D.f0=eval₂RingHom φ u D.f1*d.d1 u) :
    let z:=move v (liftRat K L u)
    V(z) ((f D).map (shifted v))=V(z) ((h D).map (shifted v))*dL.d1 z := by
   intro z
   have e:=congrArg (move v) (congrArg (liftRat K L) e)
   rw [map_mul,liftRat_eval,liftRat_eval,(liftRat_d12 N NL u).1,map_mul,move_eval,move_eval,
     (move_d12 NL v _).1] at e
   exact e
end
section

theorem top_five {p q:BiPoly L} (h:OrdinaryOrder q 5) (m:OrdinaryOrder (corrected p q) 7):
    OrdinaryOrder p 5 := by
   intro i j k
   have e:=m (i+1) j (by omega)
   rw [corrected,coeff_add,coeff_C_mul,coeff_add,coeff_X_mul] at e
   cases j with
   | zero=> simpa using e
   | succ j=>
      rwa [coeff_X_mul,h (i+1) j (by omega),add_zero] at e

theorem on_stamp (ct:ChartNative47 D) (S:KerD45Syzygy D) (i:I) (k:D.k i≤3)
    (g:Curve L) (gf:Near47 g.f (sf D i)) (gh:Near47 g.h (sh D i)) :
    ∃n:ℕ, g.Core n ∧ (n=3→ OrdinaryOrder (corrected g.f g.h) 5) ∧
      (n=4 → decide (i∈off S)=false→ g.a.eval 0 ≠ 0→∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5) ∧
      bounty true n (decide (i∈off S)) ≤ area51 S i ∧ (2≤ D.k i→3≤ n) := by
   by_cases lo:D.k i≤1
   · obtain ⟨m,shape,a,b,e⟩:=ct.low i lo
     have m2:m≤2:=by omega
     refine ⟨m,⟨(gf.ord (by omega)).mpr a,(gh.ord (by omega)).mpr b,?_,by omega⟩,
       by intro q;omega,by intro q;omega,?_,by omega⟩
     · rw [gf.ord (by omega : m+1≤8),gh.ord (by omega : m+1≤8)];exact e
     · simp only [bounty,area51,ite_true];split_ifs <;> omega
   by_cases two:D.k i=2
   · obtain ⟨_,a,b,c,ex⟩:=ct.two i two
     have h3:OrdinaryOrder g.h 3:=(gh.ord (by decide : 3≤8)).mpr b
     have f3:OrdinaryOrder g.f 3:=(gf.ord (by decide : 3≤8)).mpr a
     by_cases four:OrdinaryOrder g.f 4 ∧ OrdinaryOrder g.h 4
     · refine ⟨4,⟨four.1,four.2,?_,by decide⟩,by simp,?_,?_,by intro;decide⟩
       · rw [gf.ord (by decide : 4+1≤8),gh.ord (by decide : 4+1≤8)];exact ex
       · intro _ off0
         have u:S.isU0 i:=by
           by_contra v
           have o:i∈off S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two.ge,
             fun h=>v (Finset.mem_filter.mp h).2⟩
           simp [o] at off0
         exact tilted51 ct S i u g gf gh ⟨four.1,four.2,by
           rw [gf.ord (by decide : 4+1≤8),gh.ord (by decide : 4+1≤8)];exact ex,by decide⟩
       · by_cases s:i∈off S <;> simp [bounty,area51,two,s]
     refine ⟨3,⟨f3,h3,?_,by decide⟩,fun _=>((gf.corr gh).ord (by decide : 5≤8)).mpr c,
       by simp,?_,by intro;decide⟩
     · exact not_and_or.mp four
     · by_cases s:i∈off S <;> simp [bounty,area51,two,s]
   have three:D.k i=3:=by omega
   obtain ⟨a,b,c⟩:=ct.three i three
   refine ⟨5,⟨(gf.ord (by decide : 5≤8)).mpr (top_five a c),
      (gh.ord (by decide : 5≤8)).mpr a,Or.inr (fun q=>b ((gh.ord (by decide : 6≤8)).mp q)),by decide⟩,
      by simp,by simp,by simp [bounty,area51,three],by intro;decide⟩

theorem target (D:KerD45Data) (v:L):
    ∃(grid:Bool) (z:L),(∀ P Q:K[X],hit51 D P Q v=(grid && decide ((P.map ι).eval v=z*(Q.map ι).eval v))) ∧
    ∀(S:KerD45Syzygy D) (ct:ChartNative47 D) (k:∀i,D.k i≤3) (g:Curve L),
     g.a≠0→ g.Prim→ resultant g.f g.h 5 4≠0→ Near47 g.f (shiftBi v z (f D))→ Near47 g.h (shiftBi v z (h D))→
     ∃(n:ℕ) (u:Bool), Scene.inputs g grid n u ∧ bounty grid n u≤ bounty51 S v ∧
       (∀i:I,x i=v→2≤ D.k i→ g.Core n ∧ 3≤ n) := by
   by_cases e:∃i:I,x i=v
   · obtain ⟨i,rfl⟩:=e
     refine ⟨true,y D i,?_,?_⟩
     · intro P Q
       rw [hit_grid,Bool.true_and,decide_eq_decide]
       unfold N47.y N47.x
       rw [eval_map_apply,eval_map_apply,←map_mul]
       exact ι.injective.eq_iff.symm
     · intro S ct k g an hp rn gf gh
       obtain ⟨n,a,c,d,t,b⟩:=on_stamp ct S i (k i) g gf gh
       refine ⟨n,decide (i∈off S),⟨an,hp,rn,fun _=>⟨a,c,d⟩⟩,by rwa [bounty_grid],?_⟩
       intro j w
       rw [x_inj w]; exact fun u=>⟨a,b u⟩
   · refine ⟨false,0,fun P Q=>by simp only [hit_out D P Q e,Bool.false_and],?_⟩
     intro S ct k g an hp rn _ _
     exact ⟨0,false,⟨an,hp,rn,by simp⟩,by simp [bounty],fun i hi=>(e ⟨i,hi⟩).elim⟩
end
section
variable {d: Hasse (FractionRing K[X])} (N:Native (F:=K) d)

def earns51 (D:KerD45Data) (P Q:K[X]) (B:ℕ) (v:L) :=
    let r:=r51 D P Q v
    let t:=speed51 D P Q B v
    3*r≤2*t ∧ t≤2*r ∧ (∀i:I,x i=v→2≤ D.k i→ hit51 D P Q v=true→3≤ r)

def works51 (D:KerD45Data) (P Q:K[X]) (B:ℕ) (v:L) (a:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L)
    (dL:Hasse (FractionRing L[X])) :=
  earns51 D P Q B v ∧ ∀plan:Bool,0< weight51 D P Q B v plan→ (a plan).pays
       ((h D).map (shifted v)) ((f D).map (shifted v)) dL
       (move v (liftRat K L (φ P/φ Q))) (weight51 D P Q B v plan) (speed51 D P Q B v)

variable {v:L} {B:ℕ} {grid:Bool} {z:L} {g:Curve L}
theorem hit_eq {P Q:K[X]} 
    (hv:hit51 D P Q v=(grid && decide ((P.map ι).eval v=z*(Q.map ι).eval v)))
    (s:g.Sect B) (h:s.P.eval 0=0↔(P.map ι).eval v=z*(Q.map ι).eval v) :
    hit51 D P Q v=fit51 grid s.P:=by
  rw [hv,fit51,←h]

include N NL in
theorem works (P Q:K[X]) (s:g.Sect B) (hp:g.Prim) (h:hit51 D P Q v=fit51 grid s.P)
    (r:s.r=r51 D P Q v) (M:∀j,s.M j=mass51 D P Q B v j)
    {n:ℕ} (size:∀i:I,x i=v→2≤ D.k i→ g.Core n ∧ 3≤ n)
    (scene:Scene g B ((N47.h D).map (shifted v)) ((f D).map (shifted v)))
    (y:high (8*B+100) (move v (liftRat K L (φ P/φ Q))-ψ (scene.point s)))
    (e:eval₂RingHom φ (φ P/φ Q) D.f0=eval₂RingHom φ (φ P/φ Q) D.f1*d.d1 (φ P/φ Q))
    {a:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L} {T:Finset (g.Sect B)} (hs:s∈T)
    (ok:Rack.built a grid scene dL T):
    works51 D P Q B v a dL := by
   have ht:speed51 D P Q B v=rate51 (fit51 grid s.P) s.M s.r B:=by
      rw [speed51,h,←r,←funext M]
   have b:=rateBounds51 (fit51 grid s.P) s hp
   constructor
   · unfold earns51
     dsimp only
     rw [←r,ht,h]
     refine ⟨b.1,b.2,?_⟩
     intro i hv hk hit
     have hh:s.P.eval 0=0:=(decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).2)
     obtain ⟨k,j⟩:=size i hv hk
     have e:=s.step 0
     rw [s.zero,k.first s hh] at e
     have :=s.leR (0+1)
     omega
   · intro plan
     rw [weight51,h,ht,←r]
     intro pos
     apply ok s hs _ (loc_graph NL N D v _ e) y _ plan
     by_contra! h
     have no:fit51 grid s.P=false:=by simp at h;exact h.1
     unfold Grove.earned at pos
     rw [no] at pos b
     have hz:s.r=0:=by omega
     have c:rate51 false s.M s.r B=0:=by omega
     rw [c,hz] at pos
     simp at pos

include N NL in
theorem one_site (ct:ChartNative47 D) (S:KerD45Syzygy D) (k:∀i,D.k i≤3) (B:ℕ)
    (U:Finset K) (P Q:K→ K[X]) (v:L)
    (qn:∀j∈U,((Q j).map ι).eval v≠0)
    (c:∀j∈U,liftC D (P j) (Q j)=0 ∧ liftH D (P j) (Q j)≠0)
    (cap:∀j∈U,r51 D (P j) (Q j) v≤ B)
    (graph:∀j∈U,eval₂RingHom φ (φ (P j)/φ (Q j)) D.f0 =
         eval₂RingHom φ (φ (P j)/φ (Q j)) D.f1*d.d1 (φ (P j)/φ (Q j)))
    (load:Draw51 dL):
    ∃a:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L,145*(a false).cost+263*(a true).cost≤
      408*(bounty51 S v+120*rootMultiplicity v (resultant47 D)) ∧
       ∀j∈U,works51 D (P j) (Q j) B v a dL := by
   obtain ⟨grid,z,hh,stamp⟩:=target D v
   obtain ⟨g,an,hp,rn,e,gf,gh,b⟩:=chart51 ct v z U P Q B qn c cap
   obtain ⟨n,o,input,price,size⟩:=stamp S ct k g an hp rn (near51 gf) (near51 gh)
   rw [shift51] at gf gh
   let scene:Scene g B ((h D).map (shifted v)) ((f D).map (shifted v)) :=
     ⟨z,loc_plane D v,Move51.root51,gf,gh⟩
   choose s r h0 hv m using fun j:U=>b j.val j.property
   let T:=U.attach.image s
   obtain ⟨a,t,d⟩:=load scene grid n o T input
   refine ⟨a,t.trans (Nat.mul_le_mul_left _ (Nat.add_le_add price (by rw [e]))),?_⟩
   intro j hj
   let i:U:=⟨j,hj⟩
   exact works NL N (P j) (Q j) (s i) hp (hit_eq (hh _ _) _ (hv i))
     (r i) (m i) size scene (h0 i) (graph j hj) (Finset.mem_image_of_mem s (Finset.mem_attach U i)) d
end
section

def edge (v:Σ _ : L,L) : L×L:=(v.fst,v.snd)
theorem edge_inj:Function.Injective edge:=by
  rintro ⟨x,y⟩ ⟨a,b⟩ e
  have t:x=a:=congrArg Prod.fst e
  have q:y=b:=congrArg Prod.snd e
  subst a b
  rfl

def gather (W:Finset L) (a:L→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) : Patch51 where
   rows := (W.sigma (fun v=>(a v).roots)).map ⟨edge,edge_inj⟩
   site := Prod.fst
   plot := fun v=>(a v.1).bed v.2

theorem gather_cost (W:Finset L) (a:L→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) :
    (gather W a).cost = ∑v∈W,(a v).cost:=by
   rw [Planting.cost,gather]
   simp only [Finset.sum_map,Finset.sum_sigma]
   rfl
theorem gather_provides (W:Finset L) (a:L→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) {h f:BiPoly L} {v:L} (hv:v∈W)
    {z:EL} {m t:ℕ} (e:(a v).pays (h.map (shifted v)) (f.map (shifted v)) dL (move v z) m t) :
    (gather W a).provides h f dL z v m t := by
   obtain ⟨k,hk,p⟩:=e
   exact ⟨(v,k),Finset.mem_map.mpr ⟨⟨v,k⟩,Finset.mem_sigma.mpr ⟨hv,hk⟩,rfl⟩,rfl,p⟩

theorem speed_inv (D:KerD45Data) (P Q:K[X]) (B:ℕ) (v:L) (σ:L≃ₐ[K]L):
    speed51 D P Q B (σ v)=speed51 D P Q B v:=by
   have e:mass51 D P Q B (σ v)=mass51 D P Q B v:=funext fun j=>mass51_inv D P Q B v j σ
   rw [speed51,speed51,e,hit_galois,r51,r51,Graph47.ord,Graph47.ord,order51_inv]
theorem weight_inv (D:KerD45Data) (P Q:K[X]) (B:ℕ) (v:L) (σ:L≃ₐ[K]L) (plan:Bool) :
    weight51 D P Q B (σ v) plan=weight51 D P Q B v plan:=by
   rw [weight51,weight51,hit_galois,speed_inv,r51,r51,Graph47.ord,Graph47.ord,order51_inv]

theorem gather_plan (D:KerD45Data) (P Q:K[X]) (B:ℕ) (W:Finset L)
    (closed:∀σ:L≃ₐ[K]L,∀v∈W,σ v∈W) (r:K[X]) (opn:∀v∈W,(r.map ι).eval v≠0)
    (a:L→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) (plan:Bool)
    (serve:∀v∈W,0< weight51 D P Q B v plan→ (a v).pays
       ((h D).map (shifted v)) ((f D).map (shifted v)) dL
       (move v (liftRat K L (φ P/φ Q))) (weight51 D P Q B v plan) (speed51 D P Q B v)):
    (gather W a).provided D.f1 D.f0 r dL (φ P/φ Q)
       (∑v∈W,weight51 D P Q B v plan) (∑v∈W,speed51 D P Q B v) := by
   let T:=W.filter (fun v=>0< weight51 D P Q B v plan)
   have hw:T⊆W:=Finset.filter_subset _ _
   let b: Bill K L:=⟨T,fun v=>weight51 D P Q B v plan,speed51 D P Q B,by
     intro σ v hv
     obtain ⟨hl,hm⟩:=Finset.mem_filter.mp hv
     have e:=weight_inv D P Q B v σ plan
     exact ⟨Finset.mem_filter.mpr ⟨closed _ _ hl,e.symm ▸ hm⟩,e,speed_inv D P Q B v σ⟩⟩
   refine ⟨b,⟨fun v hv=>opn v (hw hv),?_,?_⟩,?_⟩
   · apply le_of_eq
     symm
     refine Finset.sum_subset hw ?_
     intro v hv hn
     by_contra p
     exact hn (Finset.mem_filter.mpr ⟨hv,Nat.pos_of_ne_zero p⟩)
   · dsimp only [b]
     exact Finset.sum_le_sum_of_subset hw
   · dsimp only [b]
     intro v hv
     exact gather_provides W a (h:=h D) (f:=f D) (z:=liftRat K L (φ P/φ Q)) (hw hv) (serve v (hw hv) (Finset.mem_filter.mp hv).2)
end
section
variable {d: Hasse (FractionRing K[X])} (N:Native (F:=K) d)

include N NL in
theorem fill (ct:ChartNative47 D) (S:KerD45Syzygy D) (k:∀i,D.k i≤3) (B:ℕ)
    (U:Finset K) (P Q:K→ K[X]) (r:K[X]) (W:Finset L)
    (closed:∀σ:L≃ₐ[K]L,∀v∈W,σ v∈W) (opn:∀v∈W,(r.map ι).eval v≠0)
    (qn:∀v∈W,∀j∈U,((Q j).map ι).eval v≠0)
    (c:∀j∈U,liftC D (P j) (Q j)=0 ∧ liftH D (P j) (Q j)≠0)
    (cap:∀v∈W,∀j∈U,r51 D (P j) (Q j) v≤ B)
    (graph:∀j∈U,eval₂RingHom φ (φ (P j)/φ (Q j)) D.f0 =
         eval₂RingHom φ (φ (P j)/φ (Q j)) D.f1*d.d1 (φ (P j)/φ (Q j)))
    (load:Draw51 dL):
    ∃F:Bool→ Patch51,
     145*(F false).cost+263*(F true).cost≤408*∑v∈W,(bounty51 S v+120*rootMultiplicity v (resultant47 D)) ∧
     (∀j∈U,∀v∈W,earns51 D (P j) (Q j) B v) ∧
     (∀j∈U,∀plan,(F plan).provided D.f1 D.f0 r dL (φ (P j)/φ (Q j))
        (∑v∈W,weight51 D (P j) (Q j) B v plan) (∑v∈W,speed51 D (P j) (Q j) B v)) := by
   let empty:Stamp L:=⟨0,0,0,0,0,0,0⟩
   let base:Garden L (ℕ×L[X]):=⟨∅,fun _=>empty,fun _=>empty,by simp,by simp,0,0,by simp⟩
   letI:Nonempty (_root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L):=⟨∅,fun _=>base⟩
   choose! a fee work using fun v hv=>one_site NL N ct S k B U P Q v (qn v hv) c (cap v hv) graph load
   refine ⟨fun plan=>gather W (fun v=>a v plan),?_,
     fun j hj v hv=>(work v hv j hj).1,?_⟩
   · rw [gather_cost,gather_cost,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
     exact Finset.sum_le_sum fee
   · intro j hj plan
     exact gather_plan D (P j) (Q j) B W closed r opn (fun v=>a v plan) plan
       (fun v hv=>(work v hv j hj).2 plan)

#print axioms fill
end
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51 
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL: Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)

structure Gauge51 (B:ℕ) (u:L[X]) : Prop where
  un:u≠0
  unit:u.eval 0=1
  eig:u.derivative=0
  jet:X^(8*B+100)∣u-1

theorem clean51 (B:ℕ) (U:Finset K) (Q : K → L[X]) (qn:∀j∈U,(Q j).eval 0≠0) :
    ∃u, Gauge51 B u ∧ ∀j∈U,Q j∣u:=by
  let w:=∏j∈U,Q j
  have n:w.eval 0≠0:=by
    change evalRingHom 0 (∏j∈U,Q j)≠0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr qn
  have cp:IsCoprime (X:L[X]) w:=by
    simpa only [C_0,sub_zero] using ((irreducible_X_sub_C (0:L)).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp n))
  obtain ⟨r,s,e⟩:=cp.pow_left (m:=8*B+100)
  let u:=(s*w)^2
  have h:u.eval 0=1:=by
    have t:=congrArg (fun p:L[X]=>p.eval 0) e
    have v:(s*w).eval 0=1:=by simpa using t
    unfold u
    rw [eval_pow,v,one_pow]
  have z:X^(8*B+100)∣u-1:=⟨-r*(s*w+1),by unfold u;linear_combination (s*w+1)*e⟩
  refine ⟨u,⟨fun l=>by simp [l] at h,h,?_,z⟩,?_⟩
  · unfold u
    rw [sq,derivative_mul,mul_comm (s*w),CharTwo.add_self_eq_zero]
  intro j hj
  exact dvd_pow (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Q hj) s) (by decide)

theorem clear51 (B:ℕ) (U:Finset K) (y:K→ EL) (reg:∀ j∈U,high 0 (y j)):
  ∃u, Gauge51 B u ∧ ∀j∈U,∃P:L[X], ψ P=ψ u*y j ∧ high (8*B+100) (y j-ψ P):=by
  choose! A Q qn q using reg
  obtain ⟨u,e,d⟩:=clean51 B U Q qn
  refine ⟨u,e,?_⟩
  intro j hj
  obtain ⟨b,be⟩:=d j hj
  have v:ψ (b*A j)=ψ u*y j:=by
    rw [be,mul_comm (Q j),map_mul,map_mul,mul_assoc,q _ hj,pow_zero,one_mul]
  refine ⟨_,v,?_⟩
  obtain ⟨a,p⟩:=e.jet
  refine ⟨-a*A j,Q j,qn j hj,?_⟩
  have f:(Q j)*(b*A j)=u*A j:=by rw [be,mul_assoc]
  have z:A j-Q j*(b*A j)=X^(8*B+100)*(-a*A j):=by
    rw [f,←mul_assoc,←neg_mul_eq_mul_neg,←p]
    ring
  rw [←z,map_sub,map_mul ψ (Q j),mul_sub,q _ hj,pow_zero,one_mul]

end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51 
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL: Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)

def remodel (v:Curve L) (u:L[X]) : Curve L :=
  ⟨v.a,v.b*u^2,v.c*u^4,v.u*u,v.v*u^3,v.w*u^5⟩

namespace Gauge51
variable {B:ℕ} {u:L[X]} (e:Gauge51 B u) (v:Curve L)
include e
theorem maps :
   (remodel v u).h.comp (C u*X)=C (u^4)*v.h ∧
   (remodel v u).f.comp (C u*X)=C (u^5)*v.f := by
   simp only [remodel,Curve.h,Curve.f,add_comp,mul_comp,C_comp,pow_comp,X_comp,
       derivative_mul,derivative_pow,e.eig,mul_zero,add_zero,map_mul,map_pow]
   constructor <;> ring

theorem result (rn:resultant v.f v.h 5 4≠0) :
   let g:=remodel v u
   resultant g.f g.h 5 4 ≠ 0 ∧
     rootMultiplicity 0 (resultant g.f g.h 5 4)=rootMultiplicity 0 (resultant v.f v.h 5 4):=by
   intro g
   have r:=resultant_scale_variable g.f g.h 5 4 u e.un
   have d:resultant g.f g.h 5 4=u^20*resultant v.f v.h 5 4:=by
     rw [(e.maps v).2,(e.maps v).1,resultant_C_mul_left,resultant_C_mul_right] at r
     apply mul_left_cancel₀ (pow_ne_zero 20 e.un)
     rw [show u^20*resultant g.f g.h 5 4=_ from r.symm]
     ring
   have n:=mul_ne_zero (pow_ne_zero 20 e.un) rn
   rw [d,rootMultiplicity_mul n,rootMultiplicity_eq_zero (by simp [IsRoot,e.unit]),zero_add]
   exact ⟨n,rfl⟩

end Gauge51
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51 
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL: Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)

variable {B:ℕ} {u:L[X]} (e:Gauge51 B u) (v:Curve L)
include e
theorem Gauge51.cut {a b:BiPoly L} {n:ℕ} (d:a.comp (C u*X)=C (u^n)*b) :
    bcut (a-b) (8*B+100):=by
   unfold bcut
   rw [←map_pow]
   refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
   intro j
   have z:=congrArg (fun p:BiPoly L=>p.coeff j) d
   rw [comp_C_mul_X_coeff,coeff_C_mul] at z
   rw [coeff_sub,show a.coeff j-b.coeff j=(u^n-1)*b.coeff j-(u^j-1)*a.coeff j by linear_combination z]
   exact dvd_sub (dvd_mul_of_dvd_left (pow_mod51 e.jet n) _) (dvd_mul_of_dvd_left (pow_mod51 e.jet j) _)

theorem Gauge51.prim (p:v.Prim) : (remodel v u).Prim:=by
   rw [Curve.Prim,(near51 (e.cut (e.maps v).1)).res,(near51 (e.cut (e.maps v).2)).res]
   exact p

theorem Gauge51.ev {a b:BiPoly L} {n:ℕ} (d:a.comp (C u*X)=C (u^n)*b)
    {P:L[X]} {y:EL} (t:ψ P=ψ u*y): ψ (a.eval P)=ψ u^n*V(y) b:=by
   have k:=congrArg (V(y)) d
   simp only [coe_eval₂RingHom,eval₂_comp,eval₂_mul,eval₂_C,eval₂_X,map_pow,←t] at k
   rw [eval₂_at_apply,←map_pow C,eval₂_C,map_pow] at k
   exact k

end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51 
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL: Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)

theorem val_eq51 {p a:L[X]} {u:EL} {r:ℕ} (e:ψ p=ψ a*u) (an:a.eval 0≠0)
    (hr:high r u) (hn:¬high (r+1) u) :
    p≠0 ∧ rootMultiplicity 0 p=r:=by
   have n:p≠0:=by
     intro z
     apply hn
     rw [z,map_zero] at e
     have m:ψ a ≠ 0:= (_root_.map_ne_zero_iff ψ (IsFractionRing.injective L[X] EL)).mpr
       (fun w=>an (by rw [w,eval_zero]))
     rw [(mul_eq_zero.mp e.symm).resolve_left m]
     exact high.vanish _
   refine ⟨n,le_antisymm ?_ ?_⟩
   · by_contra! h
     obtain ⟨b,v⟩:=(cut_ord (n:=r+1) n).mpr h
     apply hn
     exact ⟨b,a,an,e.symm.trans (congrArg ψ v)⟩
   obtain ⟨b,q,qn,v⟩:=hr
   have z: q*p=a*(X^r*b):=by
     apply IsFractionRing.injective L[X] EL
     rw [map_mul,map_mul,e,←v,mul_left_comm]
   have cop:IsCoprime X q:=by
     simpa only [C_0,sub_zero] using ((irreducible_X_sub_C (0:L)).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp qn))
   apply (cut_ord n).mp
   exact (cop.pow_left (m:=r)).dvd_of_dvd_mul_left (by
     rw [z]
     exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

include NL in
theorem rationalChart51 (v:Curve L) (prim:v.Prim) (an:v.a≠0) (rn:resultant v.f v.h 5 4≠0)
    (U:Finset K) (y:K→ EL) (r:K→ℕ) (B:ℕ)
    (reg:∀ j∈U,high 0 (y j))
    (graph:∀j∈U,V(y j) v.f=V(y j) v.h*dL.d1 (y j))
    (hr:∀j∈U,high (r j) (V(y j) v.h))
    (he:∀j∈U,¬high (r j+1) (V(y j) v.h))
    (cap:∀j∈U,r j≤ B) :
    ∃g:Curve L, g.a≠0 ∧ g.Prim ∧ resultant g.f g.h 5 4≠0 ∧
      rootMultiplicity 0 (resultant g.f g.h 5 4)=rootMultiplicity 0 (resultant v.f v.h 5 4) ∧
      bcut (g.f-v.f) (8*B+100) ∧ bcut (g.h-v.h) (8*B+100) ∧
      ∀j∈U,∃s:g.Sect B, s.r=r j ∧ high (8*B+100) (y j-ψ s.P) := by
   obtain ⟨u,e,g⟩:=clear51 B U y reg
   have m:=e.maps v
   obtain ⟨n,d⟩:=e.result v rn
   refine ⟨remodel v u,an,e.prim v prim,n,d,e.cut m.2,e.cut m.1,?_⟩
   intro j hj
   obtain ⟨P,t,z⟩:=g j hj
   have h:=e.ev m.1 t
   have f:=e.ev m.2 t
   have hh:ψ ((remodel v u).h.eval P)=ψ (u^4)*V(y j) v.h:=by rw [map_pow];exact h
   obtain ⟨hn,rp⟩:=val_eq51 hh (by rw [eval_pow,e.unit,one_pow];exact one_ne_zero) (hr _ hj) (he _ hj)
   have test : (remodel v u).f.eval P=(remodel v u).h.eval P*P.derivative :=by
     apply IsFractionRing.injective L[X] EL
     have dp:ψ P.derivative=ψ u*dL.d1 (y j):=by
       have b:=congrArg dL.d1 t
       rw [NL.map1,hasseDeriv_one,dL.m1,NL.map1,hasseDeriv_one,e.eig,map_zero,zero_mul,add_zero] at b;exact b
     rw [f,map_mul,h,dp,graph _ hj]
     ring
   exact ⟨⟨P,hn,test,rp.le.trans (cap _ hj)⟩,rp,z⟩

#print axioms rationalChart51
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
