import ProximityPrize.SubmissionBinaryLower.CoverEven53
import ProximityPrize.SubmissionBinaryLower.CoverG53

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}

theorem Move48.noOther53 (m:Move48 x z ee db dt du ix sl back) (b:Base53 x z ee db dt du ix sl back)
    (r:Primary53 x z ee db dt du ix sl back) (alts:Other53 x z ee db dt du ix sl back) :False:=by
  rcases m.ar with ⟨ri,le,ar⟩|⟨ri,le,ar,_⟩
  · exact localCoverG53 b r alts ri le ar
  exact localCoverEven53 b r alts ri le ar

theorem Move48.Room {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back):
  db+dt+ix≤3040:=by
  by_contra h
  have lost:=le_of_not_ge h
  have b:=m.base53
  refine m.noOther53 b ?_ (.bound ?_)
  · constructor
    · linarith only [b.hz,b.n0,b.n1,b.n3,b.p8,b.op1,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,lost,b.bn,b.dn]
    · linarith only [b.hz,b.n0,b.n1,b.n3,b.op1,b.en,b.tn,b.un,b.sn,b.ha,b.ixn,b.r4,lost,b.bn,b.dn]
    · linarith only [b.hz,b.n0,b.n1,b.n3,b.p11,b.op1,b.tn,b.un,b.sn,b.ha,b.hb,b.hm,b.r0,lost,b.bn,b.dn,b.ixn]
    · linarith only [b.hz,b.n0,b.n1,b.n3,b.op1,b.en,b.dn,b.tn,b.un,b.sn,b.ha,b.r4,lost,b.bn,b.ixn]
    · linarith only [b.hz,b.n0,b.n1,b.n3,b.op1,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,lost,b.bn,b.ixn]
    · linarith only [b.hz,b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.odd,b.s,b.op1,b.en,b.tn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,lost,b.bn,b.dn,b.ixn]
    · linarith only [b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.cor,b.op1,b.tn,b.un,b.sn,b.ha,b.r0,b.r4,b.r6,b.r7,lost,b.bn,b.dn,b.ixn]
  · constructor
    · linarith only [b.hz,b.n0,b.n1,b.n3,b.op1,b.dn,b.tn,b.sn,b.ha,b.r4,lost,b.bn,b.un,b.ixn]
    · linarith only [b.hz,b.n0,b.n1,b.n3,b.op1,b.dn,b.tn,b.sn,b.ha,b.r4,lost,b.bn,b.un,b.ixn]
    · linarith only [b.hz,b.n0,b.n1,b.n3,b.op1,b.dn,b.tn,b.sn,b.ha,b.r4,lost,b.bn,b.un,b.ixn]
    · linarith only [b.hz,b.n0,b.n1,b.tight42,b.op3,b.op1,b.tn,b.sn,b.ha,b.r4,lost,b.n3,b.bn,b.dn,b.un,b.ixn]
    · linarith only [b.hz,b.n0,b.n1,b.tight42,b.op3,b.op1,b.tn,b.sn,b.ha,b.r0,b.r4,lost,b.n3,b.bn,b.dn,b.un,b.ixn]

theorem Move48.Small {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back):
  100*db+135*dt≤304000:=by
  by_contra h
  have lost:=le_of_not_ge h
  have b:=m.base53
  refine m.noOther53 b ?_ (.bound ?_)
  · constructor
    · linarith only [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.op1,b.tn,b.un,lost,b.bn,b.dn,b.ixn]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.op1,b.en,b.tn,b.un,b.ht,lost,b.bn,b.dn,b.ixn]
    · linarith only [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.op1,b.tn,b.un,lost,b.bn,b.dn,b.ixn]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.op1,b.en,b.dn,b.un,b.ht,lost,b.bn,b.tn,b.ixn]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.op1,b.dn,b.un,b.ht,lost,b.bn,b.tn,b.ixn]
    · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.odd,b.s,b.op1,b.en,b.tn,b.un,b.ht,b.ixn,b.r6,b.r7,lost,b.bn,b.dn]
    · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.tn,b.un,b.ht,b.ixn,b.r6,b.r7,lost,b.bn,b.dn]
  · constructor
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.op1,b.dn,b.ht,lost,b.bn,b.tn,b.un,b.ixn]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.op1,b.tn,b.ht,lost,b.bn,b.dn,b.un,b.ixn]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.op1,b.dn,b.ht,lost,b.bn,b.tn,b.un,b.ixn]
    · linarith only [b.n0,b.n1,b.p8,b.p9,b.p11,b.tight42,b.op3,b.op1,b.ht,lost,b.n3,b.bn,b.tn,b.dn,b.un,b.ixn]
    · linarith only [b.n0,b.n1,b.p8,b.p9,b.p11,b.op3,b.op1,b.dn,b.ht,b.ixn,lost,b.n3,b.bn,b.tn,b.un]

theorem Move48.Few {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back):
  x 4+dt≤5760:=by
  by_contra h
  have lost:=le_of_not_ge h
  have b:=m.base53
  refine m.noOther53 b ?_ (.toll ?_ (Or.inl lost))
  · constructor
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.short39,b.dn,b.tn,b.un,lost,b.n0,b.bn,b.ixn]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p11,b.short39,b.en,b.dn,b.tn,b.un,b.ht,lost,b.n0,b.bn,b.ixn]
    · linarith only [b.n1,b.n3,b.p8,b.p10,b.p11,b.short39,b.dn,b.tn,b.un,lost,b.n0,b.bn,b.ixn]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p11,b.short39,b.en,b.dn,b.tn,b.un,b.ht,lost,b.n0,b.bn,b.ixn]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.short39,b.dn,b.tn,b.un,lost,b.n0,b.bn,b.ixn]
    · linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.odd,b.s,b.short39,b.en,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,lost,b.n0,b.bn]
    · linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,lost,b.n0,b.bn]
  · constructor
    · linarith only [b.n1,b.p8,b.p9,b.p11,b.short39,b.op3,b.tn,b.ht,lost,b.n0,b.n3,b.bn,b.dn,b.un,b.ixn]
    · linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.short39,b.cor,b.tn,b.ht,b.ixn,b.r6,b.r7,lost,b.n0,b.bn,b.dn,b.un]

theorem Move48.Toll {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back):
  2072*(x 1+4*x 4+2*x 5)+8288*dt≤2072*(241443+2*x 6)+159300000:=by
  by_contra h
  have lost:=le_of_not_ge h
  have b:=m.base53
  refine m.noOther53 b ?_ (.toll ?_ (Or.inr lost))
  · constructor
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.short39,b.dn,b.tn,b.un,lost,b.n1,b.bn,b.ixn]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p11,b.short39,b.en,b.dn,b.tn,b.un,b.ht,lost,b.n1,b.bn,b.ixn]
    · linarith only [b.n0,b.n3,b.p8,b.p10,b.p11,b.short39,b.dn,b.tn,b.un,lost,b.n1,b.bn,b.ixn]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p11,b.short39,b.en,b.dn,b.tn,b.un,b.ht,lost,b.n1,b.bn,b.ixn]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.short39,b.op1,b.dn,b.un,b.ht,lost,b.n1,b.bn,b.tn,b.ixn]
    · linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.odd,b.s,b.short39,b.en,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,lost,b.n1,b.bn]
    · linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,lost,b.n1,b.bn]
  · constructor
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p11,b.short39,b.op1,b.ht,lost,b.n1,b.bn,b.tn,b.dn,b.un,b.ixn]
    · linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.short39,b.cor,b.op1,b.ht,b.ixn,b.r6,b.r7,lost,b.n1,b.bn,b.tn,b.dn,b.un]

theorem Move48.Eff {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back)
  (need:Move48.needs52 x db dt du ix back) {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5):
  9176*1478581+320*(2097152-x 4-x 5-x 6-ee)+2300*x 6+10346*j-1+8288*dt+6224*x 4+
   6640*db+2072*(4194300+x 1)≤23620000000:=by
  by_contra h
  have lost:=le_of_not_ge h
  have b:=m.base53
  refine m.noOther53 b ?_ (.meter ?_ need jn jt jo (Or.inl lost))
  · unfold Move48.needs52 at need
    constructor
    · linarith only [b.n0,b.p9,b.short39,b.op1,b.bn,b.en,b.un,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r4,need,jt,jo,lost,jn,b.n1,b.n3,b.tn,b.dn]
    · linarith only [b.n0,b.p8,b.p9,b.op1,b.bn,b.en,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,need,jt,jo,lost,jn,b.n1,b.n3,b.tn,b.ixn]
    · linarith only [b.n0,b.p10,b.p11,b.op1,b.bn,b.en,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r4,need,jt,jo,lost,jn,b.n1,b.n3,b.tn]
    · linarith only [b.n0,b.op1,b.bn,b.en,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,need,jt,jo,lost,jn,b.n1,b.n3,b.tn]
    · linarith only [b.n0,b.n1,b.p8,b.p10,b.short39,b.bn,b.en,b.dn,b.sn,b.ha,b.ixn,b.r0,need,jt,jo,lost,jn,b.n3,b.tn,b.un]
    · linarith only [b.n0,b.p9,b.p11,b.p13,b.p14,b.p16,b.odd,b.s,b.op1,b.bn,b.en,b.dn,b.un,b.sn,b.ht,b.ha,b.r6,b.r7,need,jt,jo,lost,jn,b.n1,b.n3,b.tn,b.ixn]
    · linarith only [b.n0,b.p13,b.p16,b.p17,b.op1,b.bn,b.en,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,b.r7,need,jt,jo,lost,jn,b.n1,b.n3,b.tn]
  · unfold Move48.needs52 at need
    constructor
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p11,b.op1,b.en,b.dn,b.ht,jt,jo,lost,need,jn,b.n1,b.bn,b.tn,b.un,b.ixn]
    · linarith only [b.n0,b.op1,b.bn,b.en,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r4,need,jt,jo,lost,jn,b.n1,b.n3,b.tn]
    · linarith only [b.n0,b.n3,b.p9,b.op1,b.en,b.dn,b.un,b.sn,b.ht,b.ha,b.r4,need,jt,jo,lost,jn,b.n1,b.bn,b.tn,b.ixn]
    · linarith only [b.n0,b.n3,b.p8,b.p13,b.p16,b.p17,b.op1,b.en,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,jt,jo,lost,need,jn,b.n1,b.bn,b.tn]

theorem Move48.Mid {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back)
  (need:Move48.needs52 x db dt du ix back) {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5):
  9176*1478581+320*(2097152-x 4-x 5-x 6-ee)+2300*x 6+10346*j-1+8288*dt+6224*x 4+
   6640*db+2072*(4194300+x 1) +5000*(x 4+x 5+x 6)≤23618000000+5000*13000:=by
  by_contra h
  have lost:=le_of_not_ge h
  have b:=m.base53
  refine m.noOther53 b ?_ (.meter ?_ need jn jt jo (Or.inr (Or.inl lost)))
  · unfold Move48.needs52 at need
    constructor
    · linarith only [b.n0,b.p8,b.p10,b.p11,b.short39,b.op1,b.bn,b.en,b.dn,b.sn,b.ht,b.ha,b.r4,need,jt,jo,lost,jn,b.n1,b.n3,b.tn,b.un,b.ixn]
    · linarith only [b.n1,b.p8,b.p9,b.short39,b.bn,b.en,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.r0,need,jt,lost,jn,jo,b.n0,b.n3,b.ixn]
    · linarith only [b.n0,b.p9,b.p11,b.short39,b.op1,b.bn,b.en,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r4,need,jt,jo,lost,jn,b.n1,b.n3,b.tn,b.un]
    · linarith only [b.n1,b.short39,b.bn,b.en,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,need,jt,jo,lost,jn,b.n0,b.n3,b.tn]
    · linarith only [b.n0,b.n1,b.p8,b.p10,b.short39,b.bn,b.en,b.dn,b.tn,b.sn,b.ha,b.ixn,b.r0,need,jt,lost,jn,jo,b.n3,b.un]
    · linarith only [b.p11,b.p13,b.p14,b.p16,b.odd,b.s,b.short39,b.op1,b.bn,b.en,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,need,jt,jo,lost,jn,b.n0,b.n1,b.n3,b.tn,b.ixn]
    · linarith only [b.p13,b.p16,b.p17,b.short39,b.op1,b.bn,b.en,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,b.r7,need,jt,jo,lost,jn,b.n0,b.n1,b.n3,b.tn]
  · unfold Move48.needs52 at need
    constructor
    · linarith only [b.n0,b.n1,b.p8,b.p9,b.p11,b.short39,b.en,b.dn,b.tn,b.ht,jt,lost,need,jn,jo,b.n3,b.bn,b.un,b.ixn]
    · linarith only [b.n0,b.n1,b.short39,b.bn,b.en,b.dn,b.sn,b.ha,b.ixn,b.r4,need,jn,jt,lost,jo,b.n3,b.tn,b.un]
    · linarith only [b.n0,b.n1,b.p9,b.short39,b.bn,b.en,b.dn,b.sn,b.ha,b.r4,need,jt,jo,lost,jn,b.n3,b.tn,b.un,b.ixn]
    · linarith only [b.n0,b.n1,b.p8,b.p13,b.p16,b.p17,b.short39,b.bn,b.en,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,need,jt,jo,lost,jn,b.n3,b.tn,b.un]

theorem Move48.Blend {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back)
  (need:Move48.needs52 x db dt du ix back) {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5):
  9176*1478581+320*(2097152-x 4-x 5-x 6-ee)+2300*x 6+10346*j-1+8288*dt+6224*x 4+
   6640*db+2072*(4194300+x 1) +15392*(x 4+x 5+x 6)≤23715000000+15392*13000:=by
  by_contra h
  have lost:=le_of_not_ge h
  have b:=m.base53
  refine m.noOther53 b ?_ (.meter ?_ need jn jt jo (Or.inr (Or.inr lost)))
  · unfold Move48.needs52 at need
    constructor
    · linarith only [b.n0,b.p8,b.p9,b.p11,b.short39,b.op1,b.bn,b.en,b.dn,b.sn,b.ht,b.hb,b.r4,need,jt,jo,lost,jn,b.n1,b.n3,b.tn,b.un,b.ixn]
    · linarith only [b.n1,b.p8,b.p9,b.short39,b.bn,b.en,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.r0,need,jt,lost,jn,jo,b.n0,b.n3,b.ixn]
    · linarith only [b.n1,b.p8,b.p11,b.short39,b.bn,b.en,b.dn,b.tn,b.un,b.sn,b.hb,b.r4,need,jt,lost,jn,jo,b.n0,b.n3,b.ixn]
    · linarith only [b.n1,b.p8,b.p11,b.short39,b.bn,b.en,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.r4,need,jt,lost,jn,jo,b.n0,b.n3,b.ixn]
    · linarith only [b.n0,b.n1,b.p8,b.short39,b.bn,b.en,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r0,need,jt,lost,jn,jo,b.n3,b.un]
    · linarith only [b.n1,b.p11,b.p13,b.p14,b.p16,b.odd,b.s,b.short39,b.bn,b.en,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,need,jt,lost,jn,jo,b.n0,b.n3,b.ixn]
    · linarith only [b.n1,b.p9,b.p13,b.p16,b.p17,b.short39,b.bn,b.en,b.dn,b.tn,b.un,b.ixn,b.r0,b.r6,b.r7,need,jt,lost,jn,jo,b.n0,b.n3]
  · unfold Move48.needs52 at need
    constructor
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p11,b.short39,b.en,b.dn,b.tn,b.ht,jt,lost,need,jn,jo,b.n1,b.bn,b.un,b.ixn]
    · linarith only [b.n1,b.n3,b.short39,b.en,b.dn,b.un,b.sn,b.ha,b.ixn,b.r4,need,jn,jt,lost,jo,b.n0,b.bn,b.tn]
    · linarith only [b.n1,b.n3,b.p9,b.short39,b.en,b.dn,b.un,b.sn,b.ha,b.r4,need,jn,jt,lost,jo,b.n0,b.bn,b.tn,b.ixn]
    · linarith only [b.n3,b.p8,b.p13,b.p16,b.p17,b.short39,b.bn,b.en,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,need,jt,lost,jn,jo,b.n0,b.n1]

theorem Move48.TollPass {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back)
  (need:Move48.needs52 x db dt du ix back):
  30417500000000+120076100*x 6+3051000000+415500000*db+1+84298*(8288*dt) ≤
   100000000*x 1+136862000*x 4+130236400*x 5+139074000*dt+84298*21304800:=by
  by_contra h
  have lost:=le_of_not_ge h
  have b:=m.base53
  refine m.noOther53 b ?_ (.bound ?_)
  · unfold Move48.needs52 at need
    constructor
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.op1,b.tn,b.un,b.sn,b.ht,b.hb,b.ixn,lost,need,b.bn,b.dn]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.en,b.dn,b.tn,b.un,b.ht,b.ixn,b.r0,lost,need,b.bn]
    · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.op1,b.tn,b.un,b.sn,b.ht,b.hb,b.ixn,b.r4,lost,need,b.bn,b.dn]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p11,b.en,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.ixn,lost,need,b.bn]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,lost,need,b.bn,b.tn]
    · linarith only [b.n0,b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.odd,b.s,b.op1,b.en,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r6,b.r7,lost,need,b.bn,b.tn]
    · linarith only [b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,b.r7,lost,need,b.bn,b.tn]
  · unfold Move48.needs52 at need
    constructor
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p11,b.short39,b.dn,b.tn,b.ht,lost,need,b.n0,b.bn,b.un,b.ixn]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.dn,b.tn,b.ht,lost,need,b.bn,b.un,b.ixn]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.dn,b.tn,b.ht,lost,need,b.bn,b.un,b.ixn]
    · linarith only [b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p17,b.odd,b.s,b.dn,b.tn,b.ht,lost,need,b.n3,b.bn,b.un,b.ixn]
    · linarith only [b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p17,b.odd,b.s,b.dn,b.tn,b.ht,b.ixn,lost,need,b.n3,b.bn,b.un]

theorem Move48.Wide {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back)
  (need:Move48.needs52 x db dt du ix back) {B:ℚ} (bp:0≤B)
  (spent:30417500000000+120076100*x 6 ≤
   100000000*x 1+136862000*x 4+130236400*x 5+392924000*dt+165600000*ix+84298*B):
  320*(x 4+x 5+x 6+ee)≤320*135000+B+8288*dt:=by
  by_contra h
  have lost:=le_of_not_ge h
  have b:=m.base53
  refine m.noOther53 b ?_ (.wide need bp spent lost)
  · unfold Move48.needs52 at need
    constructor
    · linarith only [b.n0,b.n1,b.n3,b.p9,b.bn,b.tail,b.dn,b.tn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,need,spent,lost,bp,b.un]
    · linarith only [b.n0,b.n1,b.n3,b.p9,b.bn,b.tail,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,need,spent,lost,bp,b.un,b.ixn]
    · linarith only [b.n0,b.n1,b.n3,b.p11,b.bn,b.tail,b.dn,b.tn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,need,spent,lost,bp,b.un]
    · linarith only [b.n1,b.n3,b.bn,b.tail,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,need,spent,lost,bp,b.n0]
    · linarith only [b.n0,b.n1,b.n3,b.p11,b.bn,b.tail,b.dn,b.tn,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,need,spent,lost,bp,b.un]
    · linarith only [b.n0,b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.odd,b.s,b.bn,b.tail,b.dn,b.tn,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,need,spent,lost,bp,b.un,b.ixn]
    · linarith only [b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.bn,b.tail,b.dn,b.tn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,b.r7,need,spent,lost,bp,b.un]
