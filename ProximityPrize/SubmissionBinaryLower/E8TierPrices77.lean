import ProximityPrize.SubmissionBinaryLower.P6NewSharp77
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
open scoped Classical BigOperators
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz udC ueF ueS ucb udR ucF uby uda ubY udo
open udH (udb feeRows linearDimension TotalSlots uki urD)
open udj (regular three)
open ueK (exceptional)
open ucg (count)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open Residual6477
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
namespace ucl.Bill77
open Scalar77
structure E8Extra77 (x : Point) : Prop where
 price54:100000000*x.x1+(242896080*x.x4+(121434182*x.x5+((-112799194)*x.x6+((-7680523)*x.z+(2856851*x.x7)))))<=29436733990864
 price55:100000000*x.x1+(245860325*x.x4+(122916697*x.x5+((-108641381)*x.x6+((-6319769)*x.z+(5052038*x.x7)))))<=30110893330526
 price58:100000000*x.x1+(232465859*x.x4+(116219189*x.x5+((-110420642)*x.x6+((-9098323)*x.z+(1942065*x.x7)))))<=28853892605047
 price60:100000000*x.x1+(242572415*x.x4+(121273190*x.x5+((-111635380)*x.x6+((-7474686)*x.z+(3193600*x.x7)))))<=29499678631017
end ucl.Bill77
/-! The 38 tier leaves use 26 distinct certificates. For each certificate,
`miss` proves the exact disjunction in the scalar formula. Failure of any
disjunction supplies a `Ready` witness, which `redeem` turns into payment. -/
namespace E8TierPrices77
open P6NewSharp77 Guard77
set_option autoImplicit false
attribute [local irreducible] rankKerD localMoment
set_option synthInstance.maxSize 4096
private structure Caps where
 lo:CapWitness
 hi:ℕ
private def Caps.atQ (c:Caps) (q:ℕ):CapWitness:=
 if q=1 then c.lo else {c.lo with Ch:=c.hi}
private abbrev Price (p:Plan) (c:Caps) (q:ℕ):=
 uhe.allowance p.b (p.J+4*p.s) p.W p.D q ((p.T+p.s*42)*q)
  (5936200000000000000*q) (c.atQ q)=true
private theorem selectQ {P:ℕ->Prop} {q:ℕ} (hq:q=1\/q=2)
 (a:P 1) (b:P 2):P q:=hq.elim (fun h => h.symm ▸ a) (fun h => h.symm ▸ b)
private def pt (x:Counts):Point:=⟨x.t,x.n,x.m,x.v,x.z,x.e,x.U⟩
private structure Line where
 r:Row
 one:ℤ
 tail:ℤ
 gate:ℤ
private def Line.value (l:Line) (x:Counts) (M Zt:ℤ):=
 l.r.eval (pt x)+l.one*M+l.tail*Zt+l.gate*x.D
private abbrev Beats (v r:Line):=
 0 < v.r.t.toNat/\(Row.scale r.r.t.toNat v.r).Dominates (Row.scale v.r.t.toNat r.r)/\
 v.r.t.toNat*r.one<=r.r.t.toNat*v.one/\v.r.t.toNat*r.tail<=r.r.t.toNat*v.tail/\
 v.r.t.toNat*r.gate<=r.r.t.toNat*v.gate
private structure Domain8 (x:Counts) (M Zt:ℤ):Prop where
 nn:(pt x).Nonneg
 gate:0<=x.D
 one:0<=M
 tail:0<=Zt
 regular:0<=2097152-x.n-x.m-x.v-x.e
private theorem promote {x:Counts} {M Zt:ℤ} {v r:Line} (d:Domain8 x M Zt)
 (ok:Beats v r) (hit:0 < r.value x M Zt):0 < v.value x M Zt:=by
 obtain ⟨p,h,i,j,k⟩:=ok
 have z:=Row.mono d.nn h
 rw [Row.atScale,Row.atScale] at z
 have w:=add_le_add (add_le_add (add_le_add z (mul_le_mul_of_nonneg_right i d.one))
  (mul_le_mul_of_nonneg_right j d.tail)) (mul_le_mul_of_nonneg_right k d.gate)
 simp only [mul_assoc,<- mul_add] at w
 exact pos_of_mul_pos_right ((mul_pos (Nat.cast_pos.mpr p) hit).trans_le w) (Int.natCast_nonneg _)
private structure Mix where
 T:ℕ
 W:ℕ
 D:ℕ
 mx:ℕ
 g:ℕ
 off:ℕ
 bw:ℕ
 caps:Caps
 row:Line
namespace Mix
variable (a : Mix)
private abbrev Valid:=
 50000<=a.T/\42*(25371-4)<=a.off/\
 2*(8514*1476740+378*2097152+1996*95500)+a.mx-1+(25371-4)*427000 < 2*a.bw/\
 2*(8514*1476740+1996*95500)+a.mx+4352*4621300<=a.W+1/\
 4352*82300+a.mx<=a.D+1
private abbrev Priced (q:ℕ):=
 uhe.allowance 8514 42779 a.W a.D q ((a.T+4352*42)*q)
  (5936200000000000000*q) (a.caps.atQ q)=true
private def weight (x:Counts) (M:ℤ):=
 une.affineWeight x.n x.m x.v x.e (x.U+M)+2*a.g*x.D
private def outer (q:ℕ) (D:ℤ):ℤ:=
 (4352+2*(a.g:ℤ))*5*(a.g*D*(((a.T:ℤ)+a.off)*q+1)+a.bw*(2*(a.g:ℤ)*(42*q)))
private def source (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*100961678-q*1387147428022) -
  (((T:ℤ)+1)*0x142f856b874eacca-q*0x54133da8158f0cf89f4)
private def cofactor (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*100918900-q*1386283071100) -
  (((T:ℤ)-H+1)*0x142c4d1b1f799d78-q*0x5401943d6cbaf556da4)
private def debt (q T H:ℕ) (x:Counts) (M Zt:ℤ):ℤ:=
 let R:=2097152-x.n-x.m-x.v-x.e
 x.n*une.localCost q T H 8514 0+(x.m-M)*une.localCost q T H 8514 1 +
 M*une.localCost q T H 12162 1+(x.e-x.U)*une.localCost q T H 8514 2 +
 x.U*une.localCost q T H 12162 2+R*une.localCost q T H 8892 2 +
 x.v*une.localCost q T H 10510 3 +
 M*(55531680*((T:ℤ)+4352*H+1)) +
 R*((feeRows 8892 4352 378 25371:ℤ)*((T:ℤ)+4352*H+1)-170492002317*q) +
 x.U*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H) -
 Zt*16780800*((T:ℤ)+1)
private def margin (q H:ℕ) (x:Counts) (M Zt:ℤ):ℤ:=
 source q (a.T*q) (a.weight x M)-cofactor q (a.T*q) H (a.weight x M) (x.t+5242874) -
  2*a.outer q x.D-2*debt q (a.T*q) H x M Zt
private abbrev Space (x:Counts) (M:ℤ):=
 7296*(x.U+M)+2*a.g*x.D<=a.mx/\
 1048575*25371<=a.weight x M/\1048575*25366<=a.weight x M-(x.t+5242874)
private theorem interpolate {q H:ℕ} (hq:q=1\/q=2) (height:H<=42*q)
 (x:Counts) (M Zt:ℤ) (lo:0 < a.margin q 0 x M Zt)
 (hi:0 < a.margin q (42*q) x M Zt):0 < a.margin q H x M Zt:=by
 have eq:42*(q:ℤ)*a.margin q H x M Zt=
  (42*(q:ℤ)-H)*a.margin q 0 x M Zt+(H:ℤ)*a.margin q (42*q) x M Zt:=by
  unfold margin cofactor debt une.localCost
  push_cast
  ring
 have l:=mul_le_mul_of_nonneg_left (show 1<=a.margin q 0 x M Zt from lo)
  (show 0<=42*(q:ℤ)-H by omega)
 have h:=mul_le_mul_of_nonneg_left (show 1<=a.margin q (42*q) x M Zt from hi)
  (Int.natCast_nonneg H)
 apply pos_of_mul_pos_right _ (show 0<=42*(q:ℤ) by positivity)
 rw [eq]
 rw [mul_one] at l h
 omega
private def site8514_0:LocalData:=(248633975459,1805826076138242,248589063901,1805400867815294)
private theorem cost8514_0 (q T H:ℕ) :
 cost site8514_0 q T H=une.localCost q T H 8514 0:=by
 rw [<- readSample 4352 8514 0 site8514_0 (by decide +kernel)]
 rfl
private def site8514_1:LocalData:=(248633975459,1805826076138242,248524434335,1804770067675072)
private theorem cost8514_1 (q T H:ℕ) :
 cost site8514_1 q T H=une.localCost q T H 8514 1:=by
 rw [<- readSample 4352 8514 1 site8514_1 (by decide +kernel)]
 rfl
private def site12162_1:LocalData:=(542387404355,5234958984974146,542186561087,5232458713800256)
private theorem cost12162_1 (q T H:ℕ) :
 cost site12162_1 q T H=une.localCost q T H 12162 1:=by
 rw [<- readSample 4352 12162 1 site12162_1 (by decide +kernel)]
 rfl
private def site8514_2:LocalData:=(248633975459,1805826076138242,248459813472,1804139415712128)
private theorem cost8514_2 (q T H:ℕ) :
 cost site8514_2 q T H=une.localCost q T H 8514 2:=by
 rw [<- readSample 4352 8514 2 site8514_2 (by decide +kernel)]
 rfl
private def site12162_2:LocalData:=(542387404355,5234958984974146,542090191680,5231171724187200)
private theorem cost12162_2 (q T H:ℕ) :
 cost site12162_2 q T H=une.localCost q T H 12162 2:=by
 rw [<- readSample 4352 12162 2 site12162_2 (by decide +kernel)]
 rfl
private def site8892_2:LocalData:=(273692290790,2055097816662636,273506614545,2053239375418950)
private theorem cost8892_2 (q T H:ℕ) :
 cost site8892_2 q T H=une.localCost q T H 8892 2:=by
 rw [<- readSample 4352 8892 2 site8892_2 (by decide +kernel)]
 rfl
private def site10510_3:LocalData:=(395009007721,3383687597706830,394688832702,3380016658591368)
private theorem cost10510_3 (q T H:ℕ) :
 cost site10510_3 q T H=une.localCost q T H 10510 3:=by
 rw [<- readSample 4352 10510 3 site10510_3 (by decide +kernel)]
 rfl
private def vertex (q H:ℕ):Line:=
 let T:ℤ:=a.T*q
 let S:=(T+1)*100961678-q*1387147428022
 let C:=(T-H+1)*100918900-q*1386283071100
 let R:=cost site8892_2 q T H+(feeRows 8892 4352 378 25371:ℤ)*(T+4352*H+1)-170492002317*q
 let B:=2*R-756*(S-C)
 let U:=cost site12162_2 q T H-cost site8514_2 q T H +
  3052350*(T+1)+5000000000000*q+16780800*(T+1)+657908420544*H
 let M:=cost site12162_1 q T H-cost site8514_1 q T H+55531680*(T+4352*H+1)
 let c:=source q (a.T*q) 26731375631-cofactor q (a.T*q) H 26731375631 5242874 -
  2*a.outer q 0-2*2097152*R
 ⟨⟨C,B-2*cost site8514_0 q T H,B-2*cost site8514_1 q T H,
  2*R+3236*(S-C)-2*cost site10510_3 q T H,0,B-2*cost site8514_2 q T H,
  7296*(S-C)-2*U,c⟩,
  7296*(S-C)-2*M,2*16780800*(T+1),2*a.g*(S-C)-2*(a.outer q 1-a.outer q 0)⟩
private theorem vertex_eq (q H:ℕ) (x:Counts) (M Zt:ℤ) :
 (a.vertex q H).value x M Zt=a.margin q H x M Zt:=by
 dsimp only [vertex,Line.value,Row.eval,pt]
 rw [<- Nat.cast_mul (α:=ℤ) a.T q,cost8514_0,cost8514_1,cost8514_2,
  cost12162_1,cost12162_2,cost8892_2,cost10510_3]
 unfold margin weight une.affineWeight source cofactor debt outer
 push_cast
 ring
private abbrev Ends (q:ℕ):=Beats (a.vertex q 0) a.row/\Beats (a.vertex q (42*q)) a.row
private abbrev Check:=a.Valid/\a.Priced 1/\a.Priced 2/\a.Ends 1/\a.Ends 2
end Mix
private inductive Ready (q:ℕ) (x:Counts) (M Zt:ℤ):Prop
 | marked (p:Plan) (c:Caps) (hp:p.Valid) (cap:p.cap=5936200000000000000)
  (pr:Price p c q) (wd:p.Width x.t x.n x.m x.v x.e x.z) (pass:MarkedPass p q (pt x))
 | sharp (a:Sharp) (c:Caps) (hp:a.Valid) (pr:Price a.p c q) (pass:a.Pass q x)
 | mixed (a:Mix) (hp:a.Valid) (pr:a.Priced q) (wd:a.Space x M)
  (lo:0 < a.margin q 0 x M Zt) (hi:0 < a.margin q (42*q) x M Zt)
private theorem mixedReady {q:ℕ} {x:Counts} {M Zt:ℤ} (hq:q=1\/q=2)
 (d:Domain8 x M Zt) (a:Mix) (ok:a.Check) (wd:a.Space x M)
 (hit:0 < a.row.value x M Zt):Ready q x M Zt:=by
 obtain ⟨hp,l,r,i,j⟩:=ok
 have h:=selectQ (P:=a.Ends) hq i j
 refine .mixed a hp (selectQ (P:=a.Priced) hq l r) wd ?_ ?_
 ·rw [<- Mix.vertex_eq]
  exact promote d h.1 hit
 ·rw [<- Mix.vertex_eq]
  exact promote d h.2 hit
private structure Graded where
 p:Plan
 caps:Caps
 row:Row
 d:Data
private abbrev Read (p:Plan) (d:Data):=DataCheck p.b p.s p.r p.u p.x p.J d
private theorem readData {p:Plan} {d:Data} (h:Read p d):inputs p=d:=
 readAll _ _ _ _ _ _ _ h
private def conservative (p:Plan):={p with refund:=0}
private abbrev Mark (b:Graded) (q H h:ℕ):=
 let v:=markedRow (conservative b.p) b.d q H h
 0 < v.t.toNat/\(Row.scale b.row.t.toNat v).Dominates (Row.scale v.t.toNat b.row)
private abbrev Marked (b:Graded) (q:ℕ):=
 Mark b q (5*q) 0/\Mark b q (42*q) 0/\Mark b q (42*q) (37*q)
private abbrev MarkCheck (b:Graded):=
 Price b.p b.caps 1/\Price b.p b.caps 2/\Read b.p b.d/\Marked b 1/\Marked b 2
private theorem markedReady {q:ℕ} {x:Counts} {M Zt:ℤ} (hq:q=1\/q=2)
 (d:Domain8 x M Zt) (b:Graded) (hp:b.p.Valid) (cap:b.p.cap=5936200000000000000)
 (ok:MarkCheck b) (wd:b.p.Width x.t x.n x.m x.v x.e x.z)
 (hit:0 < b.row.eval (pt x)):Ready q x M Zt:=by
 obtain ⟨l,r,rd,i,j⟩:=ok
 have h:=selectQ (P:=Marked b) hq i j
 have go (H h:ℕ) (v:Mark b q H h):0 < marked b.p q H h (pt x):=by
  have pos:0 < (markedRow (conservative b.p) b.d q H h).eval (pt x):=
   Row.promote d.nn hit v.1 v.2
  have eq:inputs (conservative b.p)=b.d:=readData rd
  rw [<- eq,marked_eq] at pos
  have add:marked b.p q H h (pt x)=
   marked (conservative b.p) q H h (pt x) +
    2*(2097152-x.n-x.m-x.v-x.e)*(b.p.refund:ℤ)*q:=by
   simp only [marked,credit,Plan.rawMargin,Plan.groupedDebt,Plan.localCost,
    Plan.sourcePart,Plan.cofactorPart,Plan.affineWeight,conservative,pt,Nat.cast_zero]
   ring
  rw [add]
  exact add_pos_of_pos_of_nonneg pos
   (mul_nonneg (mul_nonneg (mul_nonneg (by decide) d.regular) (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
 exact .marked b.p b.caps hp cap (selectQ (P:=Price b.p b.caps) hq l r) wd
  ⟨go _ _ h.1,go _ _ h.2.1,go _ _ h.2.2⟩
private def boost (a:Sharp) (d:Data) (u:LocalData) (q H h:ℕ):Line:=
 let T:=a.p.T*q
 let v:=corner a.p d q H h
 let w:=Guard77.slope d.src q h T-Guard77.slope d.cof q h ((T:ℤ)-H)
 let e:=cost u q T H-cost d.exc q T H+a.thin T H
 let g:=a.outer q 0
 ⟨{v with N:=2*a.c*w-2*e,c:=v.c-2*g},0,0,2*a.g*w-2*(a.outer q 1-g)⟩
private theorem boostEq (a:Sharp) (hp:a.p.x=0) (q H h:ℕ) (x:Counts) (M Zt:ℤ) :
 (boost a (inputs a.p) (sample a.p.s (a.p.b+a.c) 2) q H h).value x M Zt=
  a.margin q H h x:=by
 have eq:=corner_eq a.p q H h (pt x)
 have nz:(corner a.p (inputs a.p) q H h).N=0:=rfl
 simp only [boost,Line.value,Row.eval,pt,zero_mul,add_zero] at eq ⊢
 rw [nz,zero_mul,add_zero] at eq
 rw [show ∀ A B C D:ℤ,A+B+(C-D)=(A+C)+B-D by intros;ring,eq]
 simp only [Sharp.margin,Sharp.W,Sharp.capX,Sharp.debt,Plan.rawMargin,Plan.sourcePart,
  Plan.cofactorPart,Plan.part,inputs,capture,Guard77.slope,cost,sample,Plan.localCost,Sharp.outer,
  hp,Nat.add_zero,Nat.cast_mul]
 ring
private structure Thin where
 a:Sharp
 caps:Caps
 row:Line
 d:Data
 u:LocalData
private abbrev Triple (b:Thin) (q:ℕ):=
 Beats (boost b.a b.d b.u q (5*q) 0) b.row/\
 Beats (boost b.a b.d b.u q (42*q) 0) b.row/\
 Beats (boost b.a b.d b.u q (42*q) (37*q)) b.row
private abbrev ThinCheck (b:Thin):=
 Price b.a.p b.caps 1/\Price b.a.p b.caps 2/\Read b.a.p b.d/\
 SampleCheck b.a.p.s (b.a.p.b+b.a.c) 2 b.u/\Triple b 1/\Triple b 2
private theorem thinReady {q:ℕ} {x:Counts} {M Zt:ℤ} (hq:q=1\/q=2)
 (d:Domain8 x M Zt) (b:Thin) (hp:b.a.Valid) (ok:ThinCheck b)
 (wd:b.a.capX x<=b.a.mx/\0<=b.a.w1 x/\0<=b.a.w2 x)
 (hit:0 < b.row.value x M Zt):Ready q x M Zt:=by
 obtain ⟨l,r,rd,s,i,j⟩:=ok
 have h:=selectQ (P:=Triple b) hq i j
 have go (H h:ℕ) (v:Beats (boost b.a b.d b.u q H h) b.row) :
  0 < b.a.margin q H h x:=by
  rw [<- boostEq b.a hp.plain q H h x M Zt,readData rd,readSample _ _ _ _ s]
  exact promote d v hit
 exact .sharp b.a b.caps hp (selectQ (P:=Price b.a.p b.caps) hq l r)
  ⟨wd.1,wd.2.1,wd.2.2,go _ _ h.1,go _ _ h.2.1,go _ _ h.2.2⟩
private structure Unpaid (q:ℕ) (x:ucl.Scalar77.Point):Prop where
 hq:q=1\/q=2
 dom:Domain8 (scalarCounts x) x.x22 x.x24
 reject : ¬ Ready q (scalarCounts x) x.x22 x.x24
private def t0:Graded:=
 ⟨⟨3744,1832,790,924,613,11151,298363478,20051783719,506968999,5936200000000000000,59861079615,2997570,22939358658⟩,⟨⟨true,1935,7129477940,180,80,428085,19887738002,27015118790,0,0⟩,44087455400⟩,⟨100000000,235786152,117876230,-109617747,-8219442,-71315,14681651,-29183536950109⟩,
  ⟨![20436040,132655443256,1025605812,139099162697855176,1131009649911920971248,12977416047879978842,12376241524864,939711115252],![20417562,132484454034,1023927700,138919867701526536,1129126592867089087014,12951350708634735170,12351383653640,937661581740],(20432481524,64590200758902,20423642056,64554183042974),(20432481524,64590200758902,20411604980,64502848845682),(28504396255,101521274969346,28463151950,101326091038810),(31091350729,114343278811172,31047560102,114129571333738),(33126203642,124740644804594,33065029255,124432498046810)⟩⟩
private theorem cert0:MarkCheck t0:=by decide +kernel
private theorem miss0 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-790)*x.x4+((-790)*x.x5+(134*x.x6+((-916)*x.z+((-177)*x.x7)))) < -378840027\/
 (-1)*x.x1+((-1580)*x.x4+((-1580)*x.x5+(268*x.x6+((-1831)*x.z+((-354)*x.x7))))) < -757680055\/
 100000000*x.x1+(235786152*x.x4+(117876230*x.x5+((-109617747)*x.x6+((-8219442)*x.z+((-71315)*x.x7+(14681651*x.x20))))))<=29183536950109:=by
 by_contra fail
 apply u.reject
 refine markedReady u.hq u.dom t0 (by constructor <;> first | decide +kernel | (intro v e h;dsimp only [t0];omega)) rfl cert0 ?_ ?_
 ·dsimp only [t0,scalarCounts,Plan.Width,Plan.affineWeight]
  omega
 ·dsimp only [t0,scalarCounts,Row.eval,pt]
  omega
private def t1:Graded:=
 ⟨⟨3768,1652,741,1068,710,11309,276425559,19373918239,547249999,5936200000000000000,53992319342,3354040,26316620375⟩,⟨⟨true,2089,6888445270,180,75,428090,21466150258,28352498376,0,0⟩,45973007151⟩,⟨100000000,237373785,118670360,-106573115,-7308465,-102133,17963496,-29662870451711⟩,
  ⟨![18689775,121114413030,752095302,126997530209849130,1036339796955392856810,9570200846520328847,9126864342820,621418572502],![18671859,120951633224,750730750,126826843398902747,1034559116980991495266,9549294918664244975,9106926875200,619915746450],(19074799502,59251401716369,19065458920,59214980510957),(19074799502,59251401716369,19054376942,59168096180263),(27781380047,99240251162099,27740506102,99047220089201),(28199486099,101309026120827,28158179952,101112903113943),(32803282148,124913985856933,32742696925,124606227358787)⟩⟩
private theorem cert1:MarkCheck t1:=by decide +kernel
private theorem miss1 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-741)*x.x4+((-741)*x.x5+(327*x.x6+((-826)*x.z+((-31)*x.x7)))) < -323055664\/
 (-1)*x.x1+((-1482)*x.x4+((-1482)*x.x5+(654*x.x6+((-1651)*x.z+((-62)*x.x7))))) < -646111329\/
 100000000*x.x1+(237373785*x.x4+(118670360*x.x5+((-106573115)*x.x6+((-7308465)*x.z+((-102133)*x.x7+(17963496*x.x20))))))<=29662870451711:=by
 by_contra fail
 apply u.reject
 refine markedReady u.hq u.dom t1 (by constructor <;> first | decide +kernel | (intro v e h;dsimp only [t1];omega)) rfl cert1 ?_ ?_
 ·dsimp only [t1,scalarCounts,Plan.Width,Plan.affineWeight]
  omega
 ·dsimp only [t1,scalarCounts,Row.eval,pt]
  omega
private def t2:Mix:=
 ⟨222651999,45948062319,678919999,309000000,160,1954824,19500000000,
  ⟨⟨true,2591,16337093701,180,65,428100,26625890479,42960887028,0,0⟩,72609965031⟩,⟨⟨100000000,256151559,128067086,-120157456,0,-139,25830407,-31805181622296⟩,18196147,33258062,6091293⟩⟩
private theorem cert2:Mix.Check t2:=by decide +kernel
private theorem miss2 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-114)*x.x20+((-114)*x.x22+((-5)*x.degreeGate)) < -4828125\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(160*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(320*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256151559*x.x4+(128067086*x.x5+((-120157456)*x.x6+((-139)*x.x7+(25830407*x.x20+(18196147*x.x22+(33258062*x.x24+(6091293*x.degreeGate))))))))<=31805181622296:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t2 cert2 ?_ ?_
 ·dsimp only [t2,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t2,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t3:Mix:=
 ⟨241510820,45895062319,625919999,256000000,300,1919511,19150000000,
  ⟨⟨true,2389,16318172729,180,69,428096,24549052479,40865128056,0,0⟩,69456865986⟩,⟨⟨100000000,256151212,128066918,-120157046,0,-128,25851520,-31848065098102⟩,18202128,33257902,10593839⟩⟩
private theorem cert3:Mix.Check t3:=by decide +kernel
private theorem miss3 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-912)*x.x20+((-912)*x.x22+((-75)*x.degreeGate)) < -32000000\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(300*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(600*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256151212*x.x4+(128066918*x.x5+((-120157046)*x.x6+((-128)*x.x7+(25851520*x.x20+(18202128*x.x22+(33257902*x.x24+(10593839*x.degreeGate))))))))<=31848065098102:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t3 cert3 ?_ ?_
 ·dsimp only [t3,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t3,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t4:Thin:=
 ⟨⟨⟨2049,992,375,0,0,5967,1448860396,10655690119,103999999,5936200000000000000,8094794125,0,0⟩,488,246,19680000,5307004760⟩,⟨⟨true,398,3788668200,180,298,427867,4096900575,7883471623,0,0⟩,13719561858⟩,⟨⟨100000000,241532749,120732851,-120665739,-8320815,21,14733515,-29274861534990⟩,0,0,20904519⟩,
  ⟨![5923240,20608432024,162944432,21609483673118824,94129299964528920464,1104307204693123032,1053150538496,80861112752],![5913306,20559085890,162452400,21557740558541208,93837919334824788606,1100206059141133560,1049239377120,80535715920],(3322455169,5733278839832,3319795791,5727379585944),(3322455169,5733278839832,3316224160,5719057728392),(3322455169,5733278839832,3312654512,5710743993208),(4802924044,9465499752832,4790330387,9432554801458),(3322455169,5733278839832,3309086847,5702438376426)⟩,(5303769085,10845915817416,5290278660,10809357547080)⟩
private theorem cert4:ThinCheck t4:=by decide +kernel
private theorem miss4 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-244)*x.x20+((-123)*x.degreeGate) < -4920000\/
 (-375)*x.x4+((-375)*x.x5+((-375)*x.x6+((-496)*x.z+((-375)*x.x7+(488*x.x20+(246*x.degreeGate)))))) < -163755547\/
 (-1)*x.x1+((-750)*x.x4+((-750)*x.x5+((-750)*x.x6+((-991)*x.z+((-750)*x.x7+(976*x.x20+(492*x.degreeGate))))))) < -327511095\/
 100000000*x.x1+(241532749*x.x4+(120732851*x.x5+((-120665739)*x.x6+((-8320815)*x.z+(21*x.x7+(14733515*x.x20+(20904519*x.degreeGate)))))))<=29274861534990:=by
 by_contra fail
 apply u.reject
 refine thinReady u.hq u.dom t4 (by constructor <;> decide +kernel) cert4 ?_ ?_
 ·dsimp only [t4,scalarCounts,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,Plan.affineWeight]
  omega
 ·dsimp only [t4,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t5:Thin:=
 ⟨⟨⟨6209,3436,1330,1350,0,18317,473986742,34501618694,318884574,5936200000000000000,298342246405,0,0⟩,1510,0,26824575,16744039608⟩,⟨⟨true,1218,12267220719,180,113,428052,12517481103,24782604670,0,0⟩,43307583171⟩,⟨⟨100000000,233686668,116832536,-112029744,-9382837,245,13767651,-28792931534567⟩,0,0,0⟩,
  ⟨![62949807,684657836094,6763908594,717914982350232786,9718915145363966787774,142099300282401602781,135516598919628,11622085203330],![62917747,684151849152,6758005546,717384417179055075,9709534652200768206070,141943398101909343685,135367918853088,11608563289190],(102602453961,554231614482609,102579328865,554065259838665),(102602453961,554231614482609,102542568156,553800407999223),(102602453961,554231614482609,102505814318,553535641470117),(157589538386,987520588800949,157460905593,986447295405577),(158509197336,995354199573909,158334033626,993882132871755)⟩,(165965440136,1059528569671189,165832205643,1058396585463337)⟩
private theorem cert5:ThinCheck t5:=by decide +kernel
private theorem miss5 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-604)*x.x20 < -5364915\/
 (-665)*x.x4+((-665)*x.x5+(10*x.x6+((-859)*x.z+((-665)*x.x7+(755*x.x20))))) < -276732416\/
 (-1)*x.x1+((-2660)*x.x4+((-2660)*x.x5+(40*x.x6+((-3435)*x.z+((-2660)*x.x7+(3020*x.x20)))))) < -1106929665\/
 100000000*x.x1+(233686668*x.x4+(116832536*x.x5+((-112029744)*x.x6+((-9382837)*x.z+(245*x.x7+(13767651*x.x20))))))<=28792931534567:=by
 by_contra fail
 apply u.reject
 refine thinReady u.hq u.dom t5 (by constructor <;> decide +kernel) cert5 ?_ ?_
 ·dsimp only [t5,scalarCounts,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,Plan.affineWeight]
  omega
 ·dsimp only [t5,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t6:Mix:=
 ⟨214436107,45974062319,704919999,335000000,160,1954824,19500000000,
  ⟨⟨true,2690,16346321170,180,64,428101,27644764611,43988988629,0,0⟩,74156731217⟩,⟨⟨100000000,256151729,128067169,-120157657,0,-144,25820047,-31807600715025⟩,18193213,33258141,6088769⟩⟩
private theorem cert6:Mix.Check t6:=by decide +kernel
private theorem miss6 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-114)*x.x20+((-114)*x.x22+((-5)*x.degreeGate)) < -5234375\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(160*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(320*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256151729*x.x4+(128067169*x.x5+((-120157657)*x.x6+((-144)*x.x7+(25820047*x.x20+(18193213*x.x22+(33258141*x.x24+(6088769*x.degreeGate))))))))<=31807600715025:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t6 cert6 ?_ ?_
 ·dsimp only [t6,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t6,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t7:Mix:=
 ⟨228718146,45930062319,660919999,291000000,300,1919511,19150000000,
  ⟨⟨true,2523,16330662435,180,66,428099,25920531920,42249097203,0,0⟩,71539064626⟩,⟨⟨100000000,256151441,128067029,-120157317,0,-135,25837578,-31853995265905⟩,18198179,33258007,10587209⟩⟩
private theorem cert7:Mix.Check t7:=by decide +kernel
private theorem miss7 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-304)*x.x20+((-304)*x.x22+((-25)*x.degreeGate)) < -12125000\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(300*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(600*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256151441*x.x4+(128067029*x.x5+((-120157317)*x.x6+((-135)*x.x7+(25837578*x.x20+(18198179*x.x22+(33258007*x.x24+(10587209*x.degreeGate))))))))<=31853995265905:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t7 cert7 ?_ ?_
 ·dsimp only [t7,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t7,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t8:Thin:=
 ⟨⟨⟨1994,1045,400,0,0,5803,1289662841,10746577619,116904999,5936200000000000000,8602777400,0,0⟩,484,234,28080000,5258714360⟩,⟨⟨true,447,3820917738,180,268,427897,4602600025,8421420611,0,0⟩,14542610282⟩,⟨⟨100000000,238948519,119439790,-119370773,-9012996,26,13527706,-29067594007172⟩,0,0,18658704⟩,
  ⟨![6068082,20775595022,190467186,21784766381137100,93026945084548253240,1263373062992154345,1204847733588,99566653230],![6058100,20726273900,189921174,21733049493878100,92739533383102784400,1258855193563349979,1200539152896,99186264870],(3259433755,5576647934855,3256993965,5571170726575),(3259433755,5576647934855,3253373989,5562868407347),(3259433755,5576647934855,3249756102,5554574414873),(4876299555,9614143420455,4863613102,9580878024073),(3259433755,5576647934855,3246140304,5546288744975)⟩,(5258347221,10656580907343,5244988264,10620609260085)⟩
private theorem cert8:ThinCheck t8:=by decide +kernel
private theorem miss8 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-242)*x.x20+((-117)*x.degreeGate) < -7020000\/
 (-800)*x.x4+((-800)*x.x5+((-800)*x.x6+((-1045)*x.z+((-800)*x.x7+(968*x.x20+(468*x.degreeGate)))))) < -386319119\/
 (-1)*x.x1+((-800)*x.x4+((-800)*x.x5+((-800)*x.x6+((-1044)*x.z+((-800)*x.x7+(968*x.x20+(468*x.degreeGate))))))) < -386319120\/
 100000000*x.x1+(238948519*x.x4+(119439790*x.x5+((-119370773)*x.x6+((-9012996)*x.z+(26*x.x7+(13527706*x.x20+(18658704*x.degreeGate)))))))<=29067594007172:=by
 by_contra fail
 apply u.reject
 refine thinReady u.hq u.dom t8 (by constructor <;> decide +kernel) cert8 ?_ ?_
 ·dsimp only [t8,scalarCounts,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,Plan.affineWeight]
  omega
 ·dsimp only [t8,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t9:Thin:=
 ⟨⟨⟨2022,1077,441,462,0,6008,1268068920,11064678659,118904999,5936200000000000000,10324024620,0,0⟩,500,228,27360000,5480406812⟩,⟨⟨true,455,3934070739,180,263,427902,4680963644,8612937231,0,0⟩,14886462319⟩,⟨⟨100000000,233455696,116694557,-110538778,-8971774,30,14906040,-28932027003105⟩,0,0,18680457⟩,
  ⟨![6474698,22935000011,208497597,24049064151527106,106273430940401402370,1431285686280383857,1364981860781,112328298005],![6464383,22882300744,207917632,23993805026416822,105955750840069920716,1426323289488421443,1360249345304,111911882776],(3441950225,5995528331751,3439457987,5989807251323),(3441950225,5995528331751,3435684047,5981008519211),(3441950225,5995528331751,3431912260,5972218489525),(5317594667,10790337346404,5304154387,10754064353131),(5417364974,11067230427827,5398988657,11016994876091)⟩,(5600317475,11580303900751,5586392510,11542031777025)⟩
private theorem cert9:ThinCheck t9:=by decide +kernel
private theorem miss9 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-125)*x.x20+((-57)*x.degreeGate) < -3420000\/
 (-882)*x.x4+((-882)*x.x5+(42*x.x6+((-1077)*x.z+((-882)*x.x7+(1000*x.x20+(456*x.degreeGate)))))) < -392470748\/
 (-1)*x.x1+((-882)*x.x4+((-882)*x.x5+(42*x.x6+((-1076)*x.z+((-882)*x.x7+(1000*x.x20+(456*x.degreeGate))))))) < -392470749\/
 100000000*x.x1+(233455696*x.x4+(116694557*x.x5+((-110538778)*x.x6+((-8971774)*x.z+(30*x.x7+(14906040*x.x20+(18680457*x.degreeGate)))))))<=28932027003105:=by
 by_contra fail
 apply u.reject
 refine thinReady u.hq u.dom t9 (by constructor <;> decide +kernel) cert9 ?_ ?_
 ·dsimp only [t9,scalarCounts,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,Plan.affineWeight]
  omega
 ·dsimp only [t9,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t10:Mix:=
 ⟨203188591,46013062319,743919999,374000000,160,1954824,19500000000,
  ⟨⟨true,2839,16360208976,180,62,428103,29173032815,45531144639,0,0⟩,76476909209⟩,⟨⟨100000000,256151984,128067292,-120157958,0,-152,25804507,-31811229692401⟩,18188811,33258258,6084982⟩⟩
private theorem cert10:Mix.Check t10:=by decide +kernel
private theorem miss10 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-114)*x.x20+((-114)*x.x22+((-5)*x.degreeGate)) < -5843750\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(160*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(320*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256151984*x.x4+(128067292*x.x5+((-120157958)*x.x6+((-152)*x.x7+(25804507*x.x20+(18188811*x.x22+(33258258*x.x24+(6084982*x.degreeGate))))))))<=31811229692401:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t10 cert10 ?_ ?_
 ·dsimp only [t10,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t10,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t11:Mix:=
 ⟨224304180,45943062319,673919999,304000000,300,1919511,19150000000,
  ⟨⟨true,2572,16335322772,180,66,428099,26430002461,42763228081,0,0⟩,72312591137⟩,⟨⟨100000000,256151526,128067070,-120157417,0,-138,25832398,-31856198373735⟩,18196712,33258047,10584746⟩⟩
private theorem cert11:Mix.Check t11:=by decide +kernel
private theorem miss11 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-912)*x.x20+((-912)*x.x22+((-75)*x.degreeGate)) < -38000000\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(300*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(600*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256151526*x.x4+(128067070*x.x5+((-120157417)*x.x6+((-138)*x.x7+(25832398*x.x20+(18196712*x.x22+(33258047*x.x24+(10584746*x.degreeGate))))))))<=31856198373735:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t11 cert11 ?_ ?_
 ·dsimp only [t11,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t11,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t12:Thin:=
 ⟨⟨⟨1895,997,381,0,0,5488,1204004240,10244797366,125261666,5936200000000000000,7325536403,0,0⟩,460,221,40516667,5001389046⟩,⟨⟨true,479,3642520008,180,251,427914,4930055029,8570477885,0,0⟩,14676996371⟩,⟨⟨100000000,239981993,119954547,-119881568,-9093066,26,13088938,-29117288750901⟩,0,0,18424328⟩,
  ⟨![5475278,17752221031,165419997,18614532439522626,75243895740708285010,1038433429641973317,990328353541,82503410005],![5465803,17707836204,164922992,18567991627004922,74998892514941779436,1034535249398105023,986610755144,82173067016],(2806340511,4567347722640,2804140400,4562644498515),(2806340511,4567347722640,2800860171,4555490865919),(2806340511,4567347722640,2797581935,4548344782807),(4202350038,7882620671583,4190863121,7853962641459),(2806340511,4567347722640,2794305692,4541206245193)⟩,(4528060481,8727747440620,4515971505,8696784481927)⟩
private theorem cert12:ThinCheck t12:=by decide +kernel
private theorem miss12 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-920)*x.x20+((-442)*x.degreeGate) < -40516667\/
 (-762)*x.x4+((-762)*x.x5+((-762)*x.x6+((-997)*x.z+((-762)*x.x7+(920*x.x20+(442*x.degreeGate)))))) < -394865548\/
 (-1)*x.x1+((-762)*x.x4+((-762)*x.x5+((-762)*x.x6+((-996)*x.z+((-762)*x.x7+(920*x.x20+(442*x.degreeGate))))))) < -394865549\/
 100000000*x.x1+(239981993*x.x4+(119954547*x.x5+((-119881568)*x.x6+((-9093066)*x.z+(26*x.x7+(13088938*x.x20+(18424328*x.degreeGate)))))))<=29117288750901:=by
 by_contra fail
 apply u.reject
 refine thinReady u.hq u.dom t12 (by constructor <;> decide +kernel) cert12 ?_ ?_
 ·dsimp only [t12,scalarCounts,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,Plan.affineWeight]
  omega
 ·dsimp only [t12,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t13:Thin:=
 ⟨⟨⟨1973,1042,429,460,0,5832,1161900247,10771720639,129819999,5936200000000000000,9368534461,0,0⟩,488,225,41250000,5344586228⟩,⟨⟨true,497,3829865586,180,243,427922,5108680045,8936448479,0,0⟩,15319626056⟩,⟨⟨100000000,234980526,117455968,-111552907,-8942437,31,14622879,-28958981574468⟩,0,0,18806297⟩,
  ⟨![6080903,20898544375,188832803,21913688001384398,93968183426991073762,1257977596778109850,1199702209501,98429302405],![6070904,20849003051,188289921,21861740215813530,93678468914522214870,1253472530927502574,1195405839269,98052179681],(3176653557,5387942831859,3174272360,5382632522617),(3176653557,5387942831859,3170704962,5374527535508),(3176653557,5387942831859,3167139647,5366430763751),(4900623090,9682048624836,4887891680,9648601800180),(5040065027,10059817359439,5022565445,10013078477180)⟩,(5167734793,10409404658843,5154532091,10374065295199)⟩
private theorem cert13:ThinCheck t13:=by decide +kernel
private theorem miss13 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-488)*x.x20+((-225)*x.degreeGate) < -20625000\/
 (-858)*x.x4+((-858)*x.x5+(62*x.x6+((-1042)*x.z+((-858)*x.x7+(976*x.x20+(450*x.degreeGate)))))) < -418667905\/
 (-1)*x.x1+((-858)*x.x4+((-858)*x.x5+(62*x.x6+((-1041)*x.z+((-858)*x.x7+(976*x.x20+(450*x.degreeGate))))))) < -418667906\/
 100000000*x.x1+(234980526*x.x4+(117455968*x.x5+((-111552907)*x.x6+((-8942437)*x.z+(31*x.x7+(14622879*x.x20+(18806297*x.degreeGate)))))))<=28958981574468:=by
 by_contra fail
 apply u.reject
 refine thinReady u.hq u.dom t13 (by constructor <;> decide +kernel) cert13 ?_ ?_
 ·dsimp only [t13,scalarCounts,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,Plan.affineWeight]
  omega
 ·dsimp only [t13,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t14:Mix:=
 ⟨195560629,46042062319,772919999,403000000,160,1954824,19500000000,
  ⟨⟨true,2950,16370461719,180,60,428105,30309391815,46677756382,0,0⟩,78201953250⟩,⟨⟨100000000,256152173,128067384,-120158183,0,-158,25792950,-31813928396919⟩,18185537,33258346,6082165⟩⟩
private theorem cert14:Mix.Check t14:=by decide +kernel
private theorem miss14 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-114)*x.x20+((-114)*x.x22+((-5)*x.degreeGate)) < -6296875\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(160*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(320*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256152173*x.x4+(128067384*x.x5+((-120158183)*x.x6+((-158)*x.x7+(25792950*x.x20+(18185537*x.x22+(33258346*x.x24+(6082165*x.degreeGate))))))))<=31813928396919:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t14 cert14 ?_ ?_
 ·dsimp only [t14,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t14,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t15:Mix:=
 ⟨221347247,45952062319,682919999,313000000,300,1919511,19150000000,
  ⟨⟨true,2606,16338491802,180,65,428100,26782650279,43119044929,0,0⟩,72847900941⟩,⟨⟨100000000,256151585,128067099,-120157487,0,-140,25828813,-31857723394019⟩,18195696,33258074,10583041⟩⟩
private theorem cert15:Mix.Check t15:=by decide +kernel
private theorem miss15 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-912)*x.x20+((-912)*x.x22+((-75)*x.degreeGate)) < -39125000\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(300*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(600*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256151585*x.x4+(128067099*x.x5+((-120157487)*x.x6+((-140)*x.x7+(25828813*x.x20+(18195696*x.x22+(33258074*x.x24+(10583041*x.degreeGate))))))))<=31857723394019:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t15 cert15 ?_ ?_
 ·dsimp only [t15,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t15,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t16:Thin:=
 ⟨⟨⟨1833,990,382,0,0,5317,1074558777,10045082506,140416666,5936200000000000000,7021928393,0,0⟩,450,211,56266667,4881800318⟩,⟨⟨true,537,3571496460,180,227,427938,5523926366,9093325674,0,0⟩,15425755900⟩,⟨⟨100000000,238634066,119279412,-119204079,-9319809,30,12847296,-29033528889769⟩,0,0,17770604⟩,
  ⟨![5267479,16609677492,161961360,17416489970088000,68387322526689025035,987086287916980680,941359853280,80211302160],![5258203,16567282438,161471310,17372035583558353,68159548190765883943,983337723205993155,937784939520,79887869490],(2592332991,4107621299938,2590296384,4103352475352),(2592332991,4107621299938,2587158432,4096706392973),(2592332991,4107621299938,2584022459,4090067561650),(3936968980,7217061786240,3925977954,7190251221492),(2592332991,4107621299938,2580888465,4083435977425)⟩,(4206637566,7898500204588,4195138784,7869791560600)⟩
private theorem cert16:ThinCheck t16:=by decide +kernel
private theorem miss16 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-900)*x.x20+((-422)*x.degreeGate) < -56266667\/
 (-382)*x.x4+((-382)*x.x5+((-382)*x.x6+((-495)*x.z+((-382)*x.x7+(450*x.x20+(211*x.degreeGate)))))) < -201295221\/
 (-1)*x.x1+((-764)*x.x4+((-764)*x.x5+((-764)*x.x6+((-989)*x.z+((-764)*x.x7+(900*x.x20+(422*x.degreeGate))))))) < -402590443\/
 100000000*x.x1+(238634066*x.x4+(119279412*x.x5+((-119204079)*x.x6+((-9319809)*x.z+(30*x.x7+(12847296*x.x20+(17770604*x.degreeGate)))))))<=29033528889769:=by
 by_contra fail
 apply u.reject
 refine thinReady u.hq u.dom t16 (by constructor <;> decide +kernel) cert16 ?_ ?_
 ·dsimp only [t16,scalarCounts,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,Plan.affineWeight]
  omega
 ·dsimp only [t16,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t17:Thin:=
 ⟨⟨⟨1841,976,408,424,0,5455,1089946151,10084196146,138426666,5936200000000000000,7810223708,0,0⟩,456,208,55466667,5014706190⟩,⟨⟨true,529,3585477473,180,230,427935,5445947163,9029327484,0,0⟩,15336749196⟩,⟨⟨100000000,234281274,117103969,-111067281,-8955510,32,14757504,-28948908066227⟩,0,0,18743279⟩,
  ⟨![5327784,17130156824,155190344,17962251593098472,72055465571027803216,967137259048981156,922334952320,75771625800],![5318426,17086772450,154714056,17916759830355000,71818100621483642350,963439028115521300,918808040656,75461721400],(2588638217,4100630181796,2586568111,4096314132260),(2588638217,4100630181796,2583452120,4089704761020),(2588638217,4100630181796,2580338080,4083102569460),(4024017101,7444215871924,4012854028,7416755848292),(4086931045,7603402999700,4071709603,7565510795622)⟩,(4214258837,7928587819348,4202737060,7899780670660)⟩
private theorem cert17:ThinCheck t17:=by decide +kernel
private theorem miss17 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-912)*x.x20+((-416)*x.degreeGate) < -55466667\/
 (-408)*x.x4+((-408)*x.x5+(16*x.x6+((-488)*x.z+((-408)*x.x7+(456*x.x20+(208*x.degreeGate)))))) < -202623443\/
 (-1)*x.x1+((-816)*x.x4+((-816)*x.x5+(32*x.x6+((-975)*x.z+((-816)*x.x7+(912*x.x20+(416*x.degreeGate))))))) < -405246887\/
 100000000*x.x1+(234281274*x.x4+(117103969*x.x5+((-111067281)*x.x6+((-8955510)*x.z+(32*x.x7+(14757504*x.x20+(18743279*x.degreeGate)))))))<=28948908066227:=by
 by_contra fail
 apply u.reject
 refine thinReady u.hq u.dom t17 (by constructor <;> decide +kernel) cert17 ?_ ?_
 ·dsimp only [t17,scalarCounts,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,Plan.affineWeight]
  omega
 ·dsimp only [t17,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t18:Mix:=
 ⟨190384391,46063062319,793919999,424000000,160,1954824,19500000000,
  ⟨⟨true,3030,16377918260,180,59,428106,31132298438,47508119546,0,0⟩,79451226307⟩,⟨⟨100000000,256152311,128067451,-120158345,0,-162,25784580,-31815882875908⟩,18183167,33258410,6080125⟩⟩
private theorem cert18:Mix.Check t18:=by decide +kernel
private theorem miss18 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-114)*x.x20+((-114)*x.x22+((-5)*x.degreeGate)) < -6625000\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(160*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(320*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256152311*x.x4+(128067451*x.x5+((-120158345)*x.x6+((-162)*x.x7+(25784580*x.x20+(18183167*x.x22+(33258410*x.x24+(6080125*x.degreeGate))))))))<=31815882875908:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t18 cert18 ?_ ?_
 ·dsimp only [t18,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t18,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t19:Mix:=
 ⟨220700581,45954062319,684919999,315000000,300,1919511,19150000000,
  ⟨⟨true,2614,16339237456,180,65,428100,26861030180,43198170484,0,0⟩,72966962104⟩,⟨⟨100000000,256151598,128067105,-120157502,0,-140,25828016,-31858062354048⟩,18195470,33258080,10582662⟩⟩
private theorem cert19:Mix.Check t19:=by decide +kernel
private theorem miss19 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-304)*x.x20+((-304)*x.x22+((-25)*x.degreeGate)) < -13125000\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(300*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(600*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256151598*x.x4+(128067105*x.x5+((-120157502)*x.x6+((-140)*x.x7+(25828016*x.x20+(18195470*x.x22+(33258080*x.x24+(10582662*x.degreeGate))))))))<=31858062354048:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t19 cert19 ?_ ?_
 ·dsimp only [t19,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t19,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t20:Thin:=
 ⟨⟨⟨1703,924,378,0,0,5018,966731587,9377457639,156139999,5936200000000000000,6219458973,0,0⟩,421,194,77600000,4614174676⟩,⟨⟨true,597,3334192060,180,206,427959,6140052459,9472147367,0,0⟩,15875334967⟩,⟨⟨100000000,234755994,117338133,-117258306,-9217437,33,13991807,-28897188811094⟩,0,0,18022901⟩,
  ⟨![4640066,13784476928,131695256,14454055752226266,53499484787685052578,756780694710929581,721723087008,60876292400],![4631353,13747014400,131268368,14414773488267571,53309929932340086740,753708201450700111,718792925928,60613328776],(2086521944,3075137981617,2084767178,3071712650305),(2086521944,3075137981617,2082048163,3066358683297),(2086521944,3075137981617,2079330995,3061011003477),(3247693529,5585527273405,3238024790,5563403790945),(2086521944,3075137981617,2076615674,3055669607151)⟩,(3396520700,5937019064075,3386551993,5913847752197)⟩
private theorem cert20:ThinCheck t20:=by decide +kernel
private theorem miss20 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-421)*x.x20+((-194)*x.degreeGate) < -38800000\/
 (-756)*x.x4+((-756)*x.x5+((-756)*x.x6+((-924)*x.z+((-756)*x.x7+(842*x.x20+(388*x.degreeGate)))))) < -384590701\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+((-756)*x.x6+((-923)*x.z+((-756)*x.x7+(842*x.x20+(388*x.degreeGate))))))) < -384590702\/
 100000000*x.x1+(234755994*x.x4+(117338133*x.x5+((-117258306)*x.x6+((-9217437)*x.z+(33*x.x7+(13991807*x.x20+(18022901*x.degreeGate)))))))<=28897188811094:=by
 by_contra fail
 apply u.reject
 refine thinReady u.hq u.dom t20 (by constructor <;> decide +kernel) cert20 ?_ ?_
 ·dsimp only [t20,scalarCounts,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,Plan.affineWeight]
  omega
 ·dsimp only [t20,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t21:Thin:=
 ⟨⟨⟨4683,2645,1122,1026,0,13968,460095525,26354196713,328570373,5936200000000000000,147421752379,0,0⟩,1168,0,103745374,12964455151⟩,⟨⟨true,1255,9370354757,180,110,428055,12896988158,22265245763,0,0⟩,38083096289⟩,⟨⟨100000000,230370419,115170995,-109963424,-9472433,213,14292356,-28730828506699⟩,0,0,0⟩,
  ⟨![36954990,306957388095,3085830909,321867794357976690,3326232432884331502530,49476659521783894785,47184670283877,4081784146965],![36930443,306661168468,3082332896,321557185913517658,3322037340579792548108,49406029887793628011,47117312542904,4075615983160],(44726192301,183183598573528,44713146974,183112038619567),(44726192301,183183598573528,44691875277,182996069534943),(44726192301,183183598573528,44670608869,182880149976515),(71933923170,347061353926950,71857670254,346571504734127),(69345417810,330226080328390,69244344269,329582050056415)⟩,(73191529061,355328305359720,73114375005,354829660498755)⟩
private theorem cert21:ThinCheck t21:=by decide +kernel
private theorem miss21 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-1168)*x.x20 < -51872687\/
 (-2244)*x.x4+((-2244)*x.x5+((-192)*x.x6+((-2645)*x.z+((-2244)*x.x7+(2336*x.x20))))) < -1117179452\/
 (-1)*x.x1+((-2244)*x.x4+((-2244)*x.x5+((-192)*x.x6+((-2644)*x.z+((-2244)*x.x7+(2336*x.x20)))))) < -1117179453\/
 100000000*x.x1+(230370419*x.x4+(115170995*x.x5+((-109963424)*x.x6+((-9472433)*x.z+(213*x.x7+(14292356*x.x20))))))<=28730828506699:=by
 by_contra fail
 apply u.reject
 refine thinReady u.hq u.dom t21 (by constructor <;> decide +kernel) cert21 ?_ ?_
 ·dsimp only [t21,scalarCounts,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,Plan.affineWeight]
  omega
 ·dsimp only [t21,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t22:Thin:=
 ⟨⟨⟨1831,970,416,421,0,5464,959925593,10045693879,157249999,5936200000000000000,7991955504,0,0⟩,453,187,74800000,5026736672⟩,⟨⟨true,601,3571776080,180,205,427960,6183555737,9753234665,0,0⟩,16415759198⟩,⟨⟨100000000,232649990,116288390,-109662851,-8885824,37,15324912,-28966900772121⟩,0,0,18515492⟩,
  ⟨![5303783,17060944891,152347715,17889677718070590,71824674318104817730,950380894698505540,906354820125,73926905365],![5294440,17017654695,151877265,17844284707976130,71587777310065984310,946729470911404300,902872547285,73622680385],(2545267456,4009307059115,2543219169,4005061282765),(2545267456,4009307059115,2540138825,3998563747330),(2545267456,4009307059115,2537060420,3992073308635),(3996165008,7378162567627,3985051380,7350881759035),(4015646583,7427274667962,4000603130,7390043760455)⟩,(4141477735,7746788213690,4130088827,7718477708418)⟩
private theorem cert22:ThinCheck t22:=by decide +kernel
private theorem miss22 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-453)*x.x20+((-187)*x.degreeGate) < -37400000\/
 (-832)*x.x4+((-832)*x.x5+(10*x.x6+((-970)*x.z+((-832)*x.x7+(906*x.x20+(374*x.degreeGate)))))) < -406120793\/
 (-1)*x.x1+((-832)*x.x4+((-832)*x.x5+(10*x.x6+((-969)*x.z+((-832)*x.x7+(906*x.x20+(374*x.degreeGate))))))) < -406120794\/
 100000000*x.x1+(232649990*x.x4+(116288390*x.x5+((-109662851)*x.x6+((-8885824)*x.z+(37*x.x7+(15324912*x.x20+(18515492*x.degreeGate)))))))<=28966900772121:=by
 by_contra fail
 apply u.reject
 refine thinReady u.hq u.dom t22 (by constructor <;> decide +kernel) cert22 ?_ ?_
 ·dsimp only [t22,scalarCounts,Sharp.capX,Sharp.w1,Sharp.w2,Sharp.W,Plan.affineWeight]
  omega
 ·dsimp only [t22,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t23:Mix:=
 ⟨184793902,46087062319,817919999,448000000,160,1954824,19500000000,
  ⟨⟨true,3121,16386493281,180,58,428107,32072769146,48457165275,0,0⟩,80879082457⟩,⟨⟨100000000,256152468,128067527,-120158531,0,-167,25775014,-31818116767707⟩,18180457,33258482,6077794⟩⟩
private theorem cert23:Mix.Check t23:=by decide +kernel
private theorem miss23 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-114)*x.x20+((-114)*x.x22+((-5)*x.degreeGate)) < -7000000\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(160*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(320*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256152468*x.x4+(128067527*x.x5+((-120158531)*x.x6+((-167)*x.x7+(25775014*x.x20+(18180457*x.x22+(33258482*x.x24+(6077794*x.degreeGate))))))))<=31818116767707:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t23 cert23 ?_ ?_
 ·dsimp only [t23,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t23,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t24:Mix:=
 ⟨222324373,45949062319,679919999,310000000,300,1919511,19150000000,
  ⟨⟨true,2595,16337373321,180,65,428100,26665080428,43000356597,0,0⟩,72669309197⟩,⟨⟨100000000,256151565,128067089,-120157464,0,-139,25830008,-31857214959260⟩,18196035,33258065,10583610⟩⟩
private theorem cert24:Mix.Check t24:=by decide +kernel
private theorem miss24 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-912)*x.x20+((-912)*x.x22+((-75)*x.degreeGate)) < -38750000\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(300*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(600*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256151565*x.x4+(128067089*x.x5+((-120157464)*x.x6+((-139)*x.x7+(25830008*x.x20+(18196035*x.x22+(33258065*x.x24+(10583610*x.degreeGate))))))))<=31857214959260:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t24 cert24 ?_ ?_
 ·dsimp only [t24,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t24,scalarCounts,Line.value,Row.eval,pt]
  omega
private def t25:Mix:=
 ⟨176789611,46124062319,854919999,485000000,160,1954824,19500000000,
  ⟨⟨true,3263,16399635434,180,57,428108,33522695291,49920233573,0,0⟩,83080256051⟩,⟨⟨100000000,256152710,128067644,-120158817,0,-175,25760264,-31821561156871⟩,18176279,33258594,6074200⟩⟩
private theorem cert25:Mix.Check t25:=by decide +kernel
private theorem miss25 {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 (-114)*x.x20+((-114)*x.x22+((-5)*x.degreeGate)) < -7578125\/
 (-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+(160*x.degreeGate)))))) < -63989653\/
 (-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+(320*x.degreeGate))))))) < -127979307\/
 100000000*x.x1+(256152710*x.x4+(128067644*x.x5+((-120158817)*x.x6+((-175)*x.x7+(25760264*x.x20+(18176279*x.x22+(33258594*x.x24+(6074200*x.degreeGate))))))))<=31821561156871:=by
 by_contra fail
 apply u.reject
 refine mixedReady u.hq u.dom t25 cert25 ?_ ?_
 ·dsimp only [t25,scalarCounts,Mix.Space,Mix.weight,une.affineWeight]
  omega
 ·dsimp only [t25,scalarCounts,Line.value,Row.eval,pt]
  omega
private theorem assemble {q:ℕ} {x:ucl.Scalar77.Point} (u:Unpaid q x) :
 ucl.Scalar77.E8Prices x where
 b0 _ _:=⟨⟨miss0 u,⟨miss1 u,miss2 u⟩⟩,⟨miss3 u,⟨miss4 u,miss5 u⟩⟩⟩
 b1 _ _:=⟨⟨miss0 u,⟨miss1 u,miss6 u⟩⟩,⟨miss7 u,⟨miss8 u,miss9 u⟩⟩⟩
 b2 _ _:=⟨⟨miss0 u,⟨miss1 u,miss10 u⟩⟩,⟨miss11 u,⟨miss12 u,miss13 u⟩⟩⟩
 b3 _ _:=⟨⟨miss0 u,⟨miss1 u,miss14 u⟩⟩,⟨miss15 u,⟨miss16 u,miss17 u⟩⟩⟩
 b4 _ _:=⟨⟨miss0 u,⟨miss1 u,miss18 u⟩⟩,⟨⟨miss19 u,miss20 u⟩,⟨miss21 u,miss22 u⟩⟩⟩
 b5 _ _:=⟨⟨miss0 u,miss1 u⟩,⟨miss23 u,miss24 u⟩⟩
 b6 _ _:=⟨miss0 u,⟨miss1 u,miss25 u⟩⟩
section
open une
open uia (Pick pad)
private theorem lineDeficit {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (kcap: ∀ i,f.k i ≤ 3) (forced:three f ⊆ Az) {gateCost mx D:ℕ} (limit:4352*82300+mx ≤ D+1) (hexc:7296*(extra f).card+gateCost ≤ mx)
 (wt:ubm Q wY+2*378*(regular f).card<=weight f+gateCost+4352*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 4352 ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i ∈ regular f then 756 else 0))
 (gapHi:(f.WF:ℤ)-1048574-(∑ i ∈ Az,(2*(f.k i:ℤ)-1))<82301):
 (ubm Q wY:ℤ) -
  (∑ i ∈ Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(8514:ℤ)*((Az.card:ℤ)-(A:ℤ))<=(D:ℤ):=by
 classical
 have site (i:I):
  (17028:ℤ)+(if i ∈ three f then (3992:ℤ) else 0)+(if i ∈ extra f then (7296:ℤ) else 0)+4352*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i ∈ regular f then 378 else 0) (if i ∈ three f then 1996 else 0)
   (if i ∈ extra f then 3648 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num [mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _ => site i)
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only [nsmul_eq_mul] at sumL
 have hw:wY-1=1048574:=rfl
 have wI:(ubm Q wY:ℤ)+756*((regular f).card:ℤ)<=
  2*(8514*1476740+378*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1+gateCost+4352*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw [hw] at h hwf
  have hpos:1<=2*(8514*1476740+378*(regular f).card+1996*(three f).card+3648*(extra f).card):=
   (fun r t e => (by omega:1<=2*(8514*1476740+378*r+1996*t+3648*e))) _ _ _
  have hW:(weight f:ℤ)=2*(8514*1476740+378*((regular f).card:ℤ)+1996*((three f).card:ℤ)+3648*((extra f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476740:=rfl;rw [hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h
  rw [hW] at h
  clear * - h
  omega
 have hEC:7296*((extra f).card:ℤ)+gateCost<=(mx:ℤ):=by exact_mod_cast hexc
 have hFitExc:=Int.natCast_nonneg (Az ∩ extra f).card
 rw [show A=1476740 from rfl]
 push_cast at sumL ⊢
 clear * - wI sumL gapHi hEC hFitExc limit
 omega
private theorem balance {s c L R g h n m b e u v j k r o z:ℤ}
 (p:c+2*e+2*(L-R+o+r+(u+v)-z) < s)
 (lo:s<=2*g) (hi:2*h<=c)
 (tail:n-m<=v-z) (rows:j-k<=L-R+u) (outer:b<=e) :
 j+(r+o)+n+b+h < g+k+m:=by omega
private theorem batchRoom {r t e g m b:ℕ} (nr:r<=2097152) (nt:t<=95320)
 (mix:7296*e+g<=m)
 (cap:2*(8514*1476740+378*2097152+1996*95500)+m-1+(25371-4)*427000 < 2*b) :
 2*(8514*1476740+378*r+1996*t+3648*e)-1+g+(25371-4)*427000 < 2*b:=by
 omega
private theorem resultWeight {w wf r t e g m b:ℕ} (hi:wf<=5669630) (nt:t<=95320)
 (mix:7296*e+g<=m) (cap:2*(8514*1476740+1996*95500)+m+4352*4621300<=b+1)
 (wt:w+2*378*r<=2*(8514*1476740+378*r+1996*t+3648*e)-1+g+4352*(wf-1048574)) :
 w<=b:=by
 have span:wf-1048574<=4621056:=Nat.sub_le_sub_right hi 1048574
 have upper:w+2*378*r<=2*(8514*1476740+378*r+1996*t+3648*e)+g+4352*4621056:=
  wt.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 4352 span))
 clear wt span hi
 omega
private theorem mixedPay (a:Mix) (b:Inputs) (hi:b.f.WF<=5669630)
 (n3:(three b.f).card<=95320) (hp:a.Valid) (pr:a.Priced b.q)
 (wd:a.Space b.counts (ones b.f).card)
 (lo:0 < a.margin b.q 0 b.counts (ones b.f).card (uo7 b.f).card)
 (high:0 < a.margin b.q (42*b.q) b.counts (ones b.f).card (uo7 b.f).card) :
 b.Paid:=by
 have pos:=a.interpolate (H:=mixed b.q b.f.F) b.hq b.window.height b.counts
  (ones b.f).card (uo7 b.f).card lo high
 clear lo high
 rcases b with ⟨u₀,u₁,q,hq,f,win,kcap,d,red,S,P,Az,native,gap,hE,gate,safe⟩
 let H:=mixed q f.F
 let T:=a.T*q
 let N:=(a.T+a.off)*q+1
 let x:Counts:=⟨(f.WF:ℤ)-5242874,count f.k 0,count f.k 1,count f.k 3,
  d.natDegree,exceptionalCount f,(udc f).card,hE.natDegree⟩
 change a.Space x (ones f).card at wd
 change 0 < a.margin q H x (ones f).card (uo7 f).card at pos
 change a.Priced q at pr
 change f.WF<=5669630 at hi
 change (three f).card<=95320 at n3
 have height:H<=42*q:=win.height
 have time:50000*q<=T:=Nat.mul_le_mul_right q hp.1
 have hT:H<=T:=by clear * - time height;omega
 obtain ⟨part,h3⟩:=ugn f kcap
 have oldW:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) ((udc f).card+(ones f).card):=by
  unfold weight;have hA:A=1476740:=rfl
  rw [hA,h3,wpL,<- Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+2*a.g*hE.natDegree
 have hW_eq:(W:ℤ)=a.weight x (ones f).card:=by
  unfold W Mix.weight
  push_cast
  rw [oldW] <;> rfl
 have mix:7296*(extra f).card+2*a.g*hE.natDegree<=a.mx:=by
  rw [wpL]
  apply Int.ofNat_le.mp
  push_cast
  exact wd.1
 have roomS:1048575*25371<=W:=by
  have t:=wd.2.1
  rw [<- hW_eq] at t
  exact_mod_cast t
 have hWF_le:f.WF<=W:=by clear * - roomS hi;omega
 have roomC:1048575*25366<=W-f.WF:=by
  have t:=wd.2.2
  rw [<- hW_eq] at t
  dsimp only [x] at t
  clear * - t
  omega
 have sr:q*25371<=T+1:=by clear * - time;omega
 have cr:q*25366<=T-H+1:=by clear * - time height;omega
 have lowG:(linearDimension 1048575 (W) 4352 q T 25371 1:ℤ)<=
  2*(Fintype.card (TotalSlots wY (W) 4352 q T 25371):ℤ):=by
  exact_mod_cast (uki wY (W) 4352 q T 25371 (by decide) roomS).1
 have highG:2*(Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366):ℤ)<=
  (linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 4351 q (T-H) 25366 (by decide) roomC).2
 have se:(linearDimension 1048575 W 4352 q T 25371 1:ℤ)=Mix.source q T W:=
  un8 _ _ _ roomS sr
 have ce:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ)=
  Mix.cofactor q T H W f.WF:=un5 _ _ _ _ _ hWF_le hT roomC cr
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ) -
   Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(4352+2*primaryDepth f i)<=T+1:=by
   clear * - time hq hd
   rcases hq with rfl|rfl <;> omega
  have r2:q*(4351+2*(primaryDepth f i-f.k i))<=T-H+1:=by
   clear * - time hq hd height
   rcases hq with rfl|rfl <;> omega
  have l:=udb _ _ _ _ r1
  have r:=udb _ _ _ _ r2
  unfold localCost
  zify [hT] at l r
  clear * - l r
  omega
 have budget:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ) +
  2*a.outer q hE.natDegree +
  2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
   ((ones f).card:ℤ)*(55531680*((T:ℤ)+4352*H+1)) +
   ((regular f).card:ℤ)*((feeRows 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q)+
   ((udc f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H)-((uo7 f).card:ℤ)*16780800*((T:ℤ)+1)) <
  (linearDimension 1048575 (W) 4352 q T 25371 1:ℤ):=by
  rw [se,ce,ugm f T H kcap]
  unfold Mix.margin at pos
  rw [<- hW_eq] at pos
  dsimp only [Mix.debt,x] at pos
  rw [<- hnr,sub_add_cancel] at pos
  dsimp only [T] at pos ⊢
  clear * - pos
  omega
 simp only [local_eq] at budget;rw [ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H)):ℤ)=
  (feeRows 8892 4352 378 25371:ℤ)*((T:ℤ)+4352*H+1)-170492002317*q:=by
  have hc:q*(25371+4*4352)<=T+4352*H+1:=by
   clear * - time
   omega
  have ct:=ubo.uvV 8892 4352 378 25371 q (T+4352*H) (by decide) (by decide) hc
  have tm:ubo.usd 8892 4352 378 25371=0xee2cb1004e:=by decide +kernel
  rw [tm] at ct
  generalize Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  omega
 have rone:(Fintype.card (uom.ws8 12162 4352 3648 25371 (T+4352*H)):ℤ)=
  55531680*((T:ℤ)+4352*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=tail_debt f (uo7 f) (uDAx f) T H hT
 have totalRows:=uCn4 f T H height
 have nrI:(Module.finrank K (uiU.Batch hE 4352 a.g a.bw N H):ℤ)<=
  a.outer q hE.natDegree:=by
  have l:=(uiU.zCq gate.ht gate.hn 4352 a.g a.bw N).trans
   (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2*a.g) height)) _))
  unfold Mix.outer
  dsimp only [N] at l
  exact_mod_cast l
 have num_surp:
  (∑ i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (une.top f i) (uia.uo0 25371 4352 (une.top f i)) q T)) +
   ((regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H)) +
    (ones f).card*Fintype.card (uom.ws8 12162 4352 3648 25371 (T+4352*H))) +
   Fintype.card (ud2 ↥(udc f) 952 25371 T H (fun _ => 3648)) +
   Module.finrank K (uiU.Batch hE 4352 a.g a.bw N H)+
   Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366) <
  Fintype.card (TotalSlots wY (W) 4352 q T 25371) +
   (∑ i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (une.top f i) (uia.uo0 25371 4352 (une.top f i)-5) q (T-H))) +
   Fintype.card (ud7 ↥(udc f) 952 25371 T H (fun _ => 3648) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp
  push_cast
  rw [rr,rone]
  push_cast at budget td totalRows ⊢
  rw [show ∀ u t q h:ℤ,
   u*(3052350*(t+1)+5000000000000*q+16780800*(t+1)+657908420544*h)=
   u*(3052350*(t+1)+5000000000000*q)+u*(16780800*(t+1)+657908420544*h)
   by intros;ring] at budget
  exact balance budget lowG highG td totalRows nrI
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)->I:=Subtype.val
 have emem (i:↥(udc f)):e i ∈ udc f:=i.property
 have eonto (i:I) (hi:i ∈ udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r ≤ 5/\∃ L:Fibre K,L≠0/\Bounds L 0 (uty (uo7 f) i) H/\
  (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
   (Polynomial.X:Fibre K)^r*L:=by
  by_cases p:i.val ∈ uo7 f
  ·rw [uty,if_pos p]
   exact uDAl f le_rfl _ p
  ·rw [uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain ⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card->I:=Sum.elim r o
 let layer:Fin (regular f).card ⊕ Fin (ones f).card->ℕ:=Sum.elim (fun _ => 378) (fun _ => 3648)
 have num_full:
  (∑ i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (une.top f i) (uia.uo0 25371 4352 (une.top f i)) q T)) +
   (∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25371 q (T+4352*H))) +
   Fintype.card (ud2 ↥(udc f) 952 25371 T H (fun _ => 3648)) +
   Module.finrank K (uiU.Batch hE 4352 a.g a.bw N H)+
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25366) <
  Fintype.card (TotalSlots wY (W) 4352 q T 25371) +
   (∑ i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (une.top f i) (uia.uo0 25371 4352 (une.top f i)-5) q (T-H))) +
   Fintype.card (ud7 ↥(udc f) 952 25371 T H (fun _ => 3648) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25371 q (T+4352*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25371 q (T+4352*H))+(ones f).card*Fintype.card (uom.ws8 12162 4352 3648 25371 (T+4352*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   ·have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
    have pp (j:Fin (regular f).card):primaryDepth f (hybrid (.inl j))=8892:=(facts j).2.2.1
    simp only [hh,pp,uom.qj1,layer,Sum.elim_inl,Finset.sum_const,
     Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   ·have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
    have pp (j:Fin (ones f).card):primaryDepth f (hybrid (.inr j))=12162:=(onefacts j).2.2.2.2.1
    simp only [hh,pp,uom.qh7,layer,Sum.elim_inr,Finset.sum_const,
     Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25366)=
   Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ 0 0
  rw [tc,gc];exact num_surp
 have cover (i:I) (hi':i ∈ regular f): ∃ j,hybrid j=i/\layer j=378:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨.inl j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
  (∃ j,hybrid j=i/\layer j=missDepth f i)\/(∃ j,e j=i/\3648=missDepth f i):=by
  by_cases hr:i ∈ regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i ∈ udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  by_cases ho:i ∈ ones f
  ·obtain ⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  ·simp [missDepth,hr,he,ho,extra] at non
 have lm:W+(25371-4)*427000 < 2*a.bw:=by
  have nr:(regular f).card<=2097152:=by clear * - part;omega
  exact batchRoom nr n3 mix hp.2.2.1
 have ln:T+(25371-4)*H < N:=by
  have off:=Nat.mul_le_mul_right q hp.2.1
  unfold N T
  rw [Nat.add_mul]
  clear * - off height
  omega
 have hwcap:wdeg wY f.F<=427000+5*wY:=by
  rw [f.fw]
  exact hi.trans (by decide)
 obtain ⟨Q,E,proper,qcap,ec,sc,wt₀,ordQ,capQ⟩:=udj.uBdm
  (J:=25371) (JB:=25371) (W:=W) (bd:=a.g) (Mx:=a.bw) (Nz:=N) (Dw:=427000) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 378 f.k (primaryDepth f) (missDepth f)
  layer (fun _ => 3648) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic) (by
   rintro (j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro (j|j);exact (facts j).2.1;exact (onefacts j).2.1)
  L (uty (uo7 f)) (fun j => by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j => (exc_site f (e j) (emem j)).2.1)
  952 (by decide) (une.top f) (fun i => by unfold une.top;split<;>decide) (fun i => if_pos (emem i))
  (fun i h => eonto i (by by_contra hz;have hh:une.top f i=4352:=if_neg hz;rw [hh] at h;omega))
  (fun i => (depth_le f i).trans (by decide)) (fun i => by decide) gate hwcap lm ln num_full
 have wt:ubm Q wY+2*378*(regular f).card<=
  weight f+2*a.g*hE.natDegree+4352*(f.WF-(wY-1)):=wt₀
 have rcard:(regular f).card+(ones f).card<=2097152:=by
  have hs:=wua f;clear * - hs part;omega
 rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper : ∀ j k,((Q.coeff j).coeff k).natDegree ≤ (a.T+4352*42)*q:=by
  intro j k
  refine (sc j k).trans ?_
  change T+4352*H<=_
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 4352 height) T
 have qw:ubm Q wY<=a.W:=by
  exact resultWeight hi n3 mix hp.2.2.2.1 wt
 have forced (z:K) (hz:z ∈ S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz
  exact uld.upI dz
 have roots: ∀ z ∈ S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw [<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i ∈ Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw [ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by unfold W;rw [Nat.add_comm];exact Nat.add_lt_add_left (ugs f (Az z) many (forced z hzS)) _)
 have deficit (z:K) (hz:z ∈ S \ E):
  (ubm Q wY:ℤ) -
   (∑ i ∈ Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8514:ℤ)*((Az z).card-(A:ℤ))<=(a.D:ℤ):=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  obtain ⟨dz⟩:=native z hzS
  have g:=gap z hzS
  rw [uld.uz9 dz kcap] at g
  exact lineDeficit kcap (forced z hzS) hp.2.2.2.2 mix wt ordQ g
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 8514 42779 ((a.T+4352*42)*q) a.W a.D (a.caps.atQ q)
   pr proper qcap upper qw roots deficit
 refine ⟨E,1,fun _ => S \ E,fun _ => cost,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
 ·intro z hz
  by_cases zz:z ∈ E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw [Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
private theorem redeem (b:Inputs) (hi:b.f.WF<=5669630) (n3:(three b.f).card<=95320)
 (ready:Ready b.q b.counts (une.ones b.f).card (une.uo7 b.f).card):b.Paid:=by
 cases ready with
 | marked p c hp cap pr wd pass =>
  unfold Price at pr
  rw [<- cap] at pr
  have paid:=p.payMarked hp 82300 p.D hp.deficit c.atQ b.hq pr b.f b.window b.kcap
   hi n3 b.d b.red b.S b.P b.Az b.native
   (fun z hz => by have h:=b.gap z hz;clear * - h;omega) wd pass
  rw [cap] at paid
  exact paid
 | sharp a c hp pr pass => exact a.pay hp b (c.atQ b.q) pr pass
 | mixed a hp pr wd l r => exact mixedPay a b hi n3 hp pr wd l r
/-- An unpaid native family satisfies every E8 tier. The count equality
includes the marked exceptional sites (x20) and the gate degree. -/
theorem e8Prices77 (b:P6NewSharp77.Inputs) (unpaid : ¬ b.Paid)
 (hi:b.f.WF<=5669630) (n3:(udj.three b.f).card<=95320)
 (plane:(b.f.WF:ℤ)-5242874+2*((ucg.count b.f.k 0:ℤ)+ucg.count b.f.k 1)<=529398)
 (ec:(ucu.exceptionalCount b.f:ℤ)+3*(ucg.count b.f.k 3:ℤ)<=285962)
 (tight42:1000*((b.f.WF:ℤ)-5242874)+1317*((ucg.count b.f.k 0:ℤ)+ucg.count b.f.k 1)<=
  322017000+1145*(ucg.count b.f.k 3:ℤ))
 (ht:(b.d.natDegree:ℤ)<=(b.f.WF:ℤ)-5242874)
 {x:ucl.Scalar77.Point} (eq:b.counts=scalarCounts x)
 (one:((une.ones b.f).card:ℤ)=x.x22) (tail:((une.uo7 b.f).card:ℤ)=x.x24) :
 ucl.Scalar77.E8Prices x:=by
 apply assemble (q:=b.q)
 refine ⟨b.hq,?_,?_⟩
 ·rw [<- eq,<- one,<- tail]
  obtain ⟨t,n,m,v,z,e,u,d⟩:=b.nonneg
  refine ⟨⟨t,n,m,v,z,e,u⟩,d,Int.natCast_nonneg _,Int.natCast_nonneg _,?_⟩
  exact (Int.natCast_nonneg (regular b.f).card).trans_eq
   (une.nr_eq_aux (une.ugn b.f b.kcap).1)
 ·rw [<- eq,<- one,<- tail]
  exact fun r => unpaid (redeem b hi n3 r)
private abbrev FullMark (a:Graded) (q H h:ℕ):=
 let v:=markedRow a.p a.d q H h
 0 < v.t.toNat/\(Row.scale a.row.t.toNat v).Dominates (Row.scale v.t.toNat a.row)
private abbrev FullEnds (a:Graded) (q:ℕ):=
 FullMark a q (5*q) 0/\FullMark a q (42*q) 0/\FullMark a q (42*q) (37*q)
private abbrev FullCheck (a:Graded):=
 Price a.p a.caps 1/\Price a.p a.caps 2/\Read a.p a.d/\FullEnds a 1/\FullEnds a 2
private theorem baseMiss {q:ℕ} {x:Counts} (hq:q=1\/q=2) (nn:(pt x).Nonneg)
 (reject : ∀ (p:Plan) (c:Caps),p.Valid->p.cap=5936200000000000000->
  Price p c q->p.Width x.t x.n x.m x.v x.e x.z->MarkedPass p q (pt x)->False)
 (a:Graded) (hp:a.p.Valid) (cap:a.p.cap=5936200000000000000)
 (ok:FullCheck a) (wd:a.p.Width x.t x.n x.m x.v x.e x.z):a.row.eval (pt x)<=0:=by
 obtain ⟨l,r,rd,i,j⟩:=ok
 have h:=selectQ (P:=FullEnds a) hq i j
 apply le_of_not_gt
 intro hit
 have go (H h:ℕ) (v:FullMark a q H h):0 < marked a.p q H h (pt x):=by
  rw [<- marked_eq,readData rd]
  exact Row.promote nn hit v.1 v.2
 exact reject a.p a.caps hp cap (selectQ (P:=Price a.p a.caps) hq l r) wd
  ⟨go _ _ h.1,go _ _ h.2.1,go _ _ h.2.2⟩
private def base54:Graded:=
 ⟨⟨4900,2200,923,1200,400,14329,363341963,25097311999,416199999,5936200000000000000,108261504533,2080000,18718226200⟩,⟨⟨true,1589,8923428364,180,92,428073,16330858093,25252189305,0,0⟩,42340046008⟩,
  ⟨100000000,242896080,121434182,-112799194,-7680523,2856851,0,-29436733990864⟩,
  ⟨![31533165,260597957060,1775876300,273256468145589500,2837421836592564182500,28731412498259863150,27400439099000,1953907596300],![31510037,260328046394,1773456300,272973446610178587,2833647936773450946994,28683891778949018150,27355119761200,1950358263700],(42756063750,173578118333550,42740409950,173497902642750),(42756063750,173578118333550,42721273750,173392301788950),(50766543950,219390562186750,50705902549,219042479541752),(62302491976,290637235371998,62232581969,290205603001070),(68899984350,333971065893150,68800537547,333327133406358)⟩⟩
private theorem check54:FullCheck base54:=by decide +kernel
private def base55:Graded:=
 ⟨⟨5000,1864,826,1082,473,14755,352143360,23859194199,429468999,5936200000000000000,92328696145,2210802,20321347640⟩,⟨⟨true,1640,8483212857,180,90,428075,16850818847,25331934552,0,0⟩,42239553764⟩,
  ⟨100000000,245860325,122916697,-108641381,-6319769,5052038,0,-30110893330526⟩,
  ⟨![27512562,228608753954,1080278404,239713398542484062,2523659691560746009124,17769776623478259314,16946597175760,1007089324740],![27490352,228355479632,1078541156,239447821454732256,2520132518895182018928,17736110995532175162,16914491097336,1004930505180],(39010332280,155886149937590,38992910964,155801729614126),(39010332280,155886149937590,38976012280,155708571512810),(47425282769,204285362718322,47366469540,203951786689722),(54249009279,246312975717720,54184233880,245927133037110),(59488343807,280160165429848,59398164820,279595696852730)⟩⟩
private theorem check55:FullCheck base55:=by decide +kernel
private def base58:Graded:=
 ⟨⟨4844,2622,1165,913,328,14416,368077373,26786032719,410813999,5936200000000000000,156903383640,1935200,17635523028⟩,⟨⟨true,1568,9523866283,180,93,428072,16119811822,25641580953,0,0⟩,43224355661⟩,
  ⟨100000000,232465859,116219189,-110420642,-9098323,1942065,0,-28853892605047⟩,
  ⟨![37808583,322081868889,3006043903,337726946112680550,3586419485888566538282,49573270167800002685,47276805263153,3941676357505],![37783680,321775267257,3002606461,337405451357939598,3581971927830034174366,49502414566594372199,47209232023073,3935667707141],(47894928889,200702221852137,47880724546,200623434104269),(47894928889,200702221852137,47858763585,200500432551582),(55383440965,243865511693561,55319454975,243489870129265),(77050058119,381330415441082,76970130627,380804239629898),(70140166585,335577544328966,70038448771,334926279615649)⟩⟩
private theorem check58:FullCheck base58:=by decide +kernel
private def base60:Graded:=
 ⟨⟨5187,2276,973,1343,439,15232,339835126,26345839559,445006999,5936200000000000000,127268816444,2383770,22794578930⟩,⟨⟨true,1699,9367372141,180,87,428078,17459674937,26824949926,0,0⟩,44921161209⟩,
  ⟨100000000,242572415,121273190,-111635380,-7474686,3193600,0,-29499678631017⟩,
  ⟨![34677925,303561888442,1966309232,318307367718258508,3505227721373165651236,33752550765690394943,32188974677000,2238152455176],![34653590,303262231960,1963719144,317993155467659300,3500795010109017899350,33698824802851390725,32137737551632,2234222426800],(49785293922,212930144684803,49767600428,212835133075747),(49785293922,212930144684803,49746583341,212712709578915),(59455078877,271387825542651,59387611800,270979136534625),(72400242530,355879899684925,72322836111,355376819412543),(82131181665,423720832574675,82019433978,422951308692627)⟩⟩
private theorem check60:FullCheck base60:=by decide +kernel
private theorem extraRows {q:ℕ} {x:ucl.Scalar77.Point} (hq:q=1\/q=2)
 (nn:(pt (scalarCounts x)).Nonneg)
 (reject : ∀ (p:Plan) (c:Caps),p.Valid->p.cap=5936200000000000000->
  Price p c q->p.Width x.x1 x.x4 x.x5 x.x6 x.x7 x.z->MarkedPass p q (pt (scalarCounts x))->False)
 (ec:x.x7+3*x.x6<=285962)
 (tight42:1000*x.x1+1317*(x.x4+x.x5)<=322017000+1145*x.x6)
 (ht:x.z<=x.x1):ucl.Bill77.E8Extra77 x:=by
 have miss:=baseMiss hq nn reject
 simp only [pt,scalarCounts,Point.Nonneg] at nn
 obtain ⟨_,n,m,v,z,_,_⟩:=nn
 constructor
 ·have h:=miss base54 (by constructor <;> first | decide +kernel | (intro v e h;dsimp only [base54];omega))
   rfl check54 (by dsimp only [base54,scalarCounts,Plan.Width,Plan.affineWeight];constructor <;> omega)
  dsimp only [base54,pt,scalarCounts,Row.eval] at h
  clear * - h
  omega
 ·have h:=miss base55 (by constructor <;> first | decide +kernel | (intro v e h;dsimp only [base55];omega))
   rfl check55 (by dsimp only [base55,scalarCounts,Plan.Width,Plan.affineWeight];constructor <;> omega)
  dsimp only [base55,pt,scalarCounts,Row.eval] at h
  clear * - h
  omega
 ·have h:=miss base58 (by constructor <;> first | decide +kernel | (intro v e h;dsimp only [base58];omega))
   rfl check58 (by dsimp only [base58,scalarCounts,Plan.Width,Plan.affineWeight];constructor <;> omega)
  dsimp only [base58,pt,scalarCounts,Row.eval] at h
  clear * - h
  omega
 ·have h:=miss base60 (by constructor <;> first | decide +kernel | (intro v e h;dsimp only [base60];omega))
   rfl check60 (by dsimp only [base60,scalarCounts,Plan.Width,Plan.affineWeight];constructor <;> omega)
  dsimp only [base60,pt,scalarCounts,Row.eval] at h
  clear * - h
  omega
theorem e8Extra77 (b:P6NewSharp77.Inputs) (unpaid : ¬ b.Paid)
 (hi:b.f.WF<=5669630) (n3:(udj.three b.f).card<=95320)
 (plane:(b.f.WF:ℤ)-5242874+2*((ucg.count b.f.k 0:ℤ)+ucg.count b.f.k 1)<=529398)
 (ec:(ucu.exceptionalCount b.f:ℤ)+3*(ucg.count b.f.k 3:ℤ)<=285962)
 (tight42:1000*((b.f.WF:ℤ)-5242874)+1317*((ucg.count b.f.k 0:ℤ)+ucg.count b.f.k 1)<=
  322017000+1145*(ucg.count b.f.k 3:ℤ))
 (ht:(b.d.natDegree:ℤ)<=(b.f.WF:ℤ)-5242874)
 {x:ucl.Scalar77.Point} (eq:b.counts=scalarCounts x)
 (one:((une.ones b.f).card:ℤ)=x.x22) (tail:((une.uo7 b.f).card:ℤ)=x.x24) :
 ucl.Bill77.E8Extra77 x:=by
 have bounds:b.counts.e+3*b.counts.v<=285962/\
  1000*b.counts.t+1317*(b.counts.n+b.counts.m)<=322017000+1145*b.counts.v/\
  b.counts.z<=b.counts.t:=⟨ec,tight42,ht⟩
 have nn:=b.nonneg
 rw [eq] at bounds nn
 apply extraRows b.hq _ _ bounds.1 bounds.2.1 bounds.2.2
 ·obtain ⟨a,b,c,d,e,f,g,_⟩:=nn
  exact ⟨a,b,c,d,e,f,g⟩
 ·intro p c hp cap pr wd pass
  apply unpaid
  apply redeem b hi n3
  rw [eq,one,tail]
  exact .marked p c hp cap pr wd pass
end E8TierPrices77
end ProximityPrize.SubmissionBinaryLower
