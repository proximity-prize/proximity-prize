import ProximityPrize.SubmissionBinaryLower.Fork53
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rateA2048_0x53:Rules53 .a 2048 ⟨1545313469,1199227926,-1191156840,406779446,583680273,-990459420,-83080318,0,444592963,0,5279395,52859666,-486260921,148674864,28975743,0,24701171⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
    · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pole.1,ue,h.q.hc,cm,rb,ez,ezr,erz,t,l,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,re,h.pay.pos,um,ut,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ue,h.q.hc,rb,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,az,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ue,h.q.hc,rb,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ue,h.q.hc,rb,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,ut,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,re,um,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ezr,erz,az,ar,t,y,s01]
    · linarith only [lev,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.q.hL,ezr,erz,t,qz,y]
    · linarith only [lev,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.cz,h.q.hL,ezr,erz,t,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,ezr,kwz,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ue,h.q.hc,rb,h.q.hL,ezr,kz,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,her,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,her,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,gr,her,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,ef,gr,her,lf,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.cz,h.q.hL,ef,gr,her,lf,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.cz,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hk,l,y,g,s0]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.cz,hk,rv,l,y,g,s07]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.cz,hs,hL,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,lmu,g,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,cm,h.cz,hk,rv,g,y,s1,s11]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,ut,uv,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,ut,uv,av,ue,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,ut,uv,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l]
      · linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,y]
      · linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,high.eq,lm,la,y,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,high.eq,high.w5,lm,g,y,t,l,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,high.eq,high.w5,lm,g,y,t,l,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s15]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,uv,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s01]
        · linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.cz,h.q.hL,high.eq,hw,high.w2,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.cz,h.q.hL,high.eq,hw,high.w2,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.cz,h.q.hL,high.eq,hw,high.w2,la,lb,cg,y]

theorem rateE2048_0x53:EvenRules53 2048 ⟨2197532348,1215855195,-1270680251,560050662,496636567,-827635432,-611162165,0,998905499,0,5329838,35347695,378602,0,0,0,0⟩:=by
  constructor
  · intro k r e w a H c b v i p T u h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
    rcases cost with t|t|t
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,erz,t]
    · linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,h.pay.floor,erz,az,t]
    · linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,h.pay.floor,erz,az,t]
  · intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    rcases step53 k (2) with s0|s0
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,rb,hg,hw,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,hg,hw,s0]
  · intro k r e w a H G c b v i p T u h lev hb0 high
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
    · rcases evenDelta53 h.q.hH hb0 with s1|s1|s1
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,lm,la,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hc,cm,high.eq,high.w2,high.w5,s01,s1]
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,cm,high.w2,high.w5,lm,la,s01,s1]
    · rcases evenDelta53 h.q.hH hb0 with s1|s1|s1
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,lm,la,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.pay.pole.1,un,cm,h.pay.floor,high.eq,high.w2,high.w5,lm,s01,s1]
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,cm,h.pay.floor,high.w2,high.w5,lm,la,s1]
    · rcases evenDelta53 h.q.hH hb0 with s1|s1|s1
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,un,h.q.hc,hg,high.eq,lm,la,s0,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,un,h.q.hc,cm,h.pay.floor,high.eq,high.w2,high.w5,s01,s1]
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,un,h.q.hc,cm,h.pay.floor,high.w2,high.w5,lm,la,s01,s1]
    · rcases evenDelta53 h.q.hH hb0 with s1|s1|s1
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,lm,la,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pole.1,un,cm,h.pay.floor,high.eq,high.w2,high.w5,s01,s1]
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,cm,h.pay.floor,high.w2,high.w5,lm,la,s1]

theorem rateF2048_0x53:Rules53 .f 2048 ⟨2086262218,1062596905,-1172957278,404174625,571128405,-975302730,-148788605,0,294502109,0,5329838,104140023,-412224841,2233877396,25458161,0,10355958⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change ZeroP45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
    · linarith only [lev,h.bi,h.q.hv.1,re,um,ut,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,az,ar,t,y]
    · have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
      linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,low,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change FarP45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩
    · rcases fx (by have:=h.q.hH;omega) with x|x
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,her,y,x]
      · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,h.q.hL,hg,her,lf,y,x]
    · rcases hp with a1|⟨a1,l⟩|a1
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,t,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,ef,gr,her,lf,a1,l,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,lf,a1,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hk,lmu,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,cm,h.cz,hk,rv,l,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,hL,g,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,cm,h.cz,hk,rv,lmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,high.eq,high.w5,lm,g,y,t,l,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s15]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,uv,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0,s01]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,high.eq,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,high.eq,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.eq,lm,la,lb,cg,y]

theorem rateG2048_0x53:Rules53 .g 2048 ⟨2033100000,868810369,-1132093293,377058145,564213146,-941270991,-234995295,0,42152550,0,5283127,61513004,-303988758,2379911642,30246090,13047821,16006703⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change Zero45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.cz,erz,t,l,x,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.2,re,ut,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
    · linarith only [lev,h.bi,h.q.he.2,re,h.q.hs,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.q.hs,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,t,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change Far45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
    · rcases h.far1 hg fx t with x|x
      · rcases hf with s0|s0
        · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.cz,h.q.hL,ef,her,lf,y,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,cm,h.pay.floor,h.cz,h.q.hL,ef,her,t,y,x,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,t,y,x]
    · rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
      · have y2: -9*H≤yT:=by linarith only [z2,y]
        linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,z2,y2,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hs,rv,lmu,xmu,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hs,rv,hL,lmu,x,y,g,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,rb,h.cz,hs,l,x,y,g,s0]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,cm,h.cz,hs,rv,l,x,y,g,s07]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,hs,hL,hX,y,s0]
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,um,ut,av,ue,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s01]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s1,s15]
        · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s01]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,y7,eq7]
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,uv,av,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,cg,y,s0,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,av,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,cg,y]

theorem rateP2048_0x53:Rules53 .p 2048 ⟨1487064905,863188620,-1133637986,407666950,534890769,-942557419,-308591123,0,69439656,0,5232924,41862338,-232118470,626473,5795786,17398576,26169420⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.cz,erz,t,l,x,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,ez,erz,kwz,l,x,qz,y]
    · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,um,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.hK,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ez,erz,kwz,t,x,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.q.hL,h.q.hX,ez,erz,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,gr,her,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,j,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,un,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,hs,rv,xmu,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,lmu,xmu,x,y,g,s0]
        · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,rb,h.cz,hs,rv,lmu,xmu,t,y,s0]
      · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,rb,h.cz,hs,rv,l,x,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,hs,y,s0]
      · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
      · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s01]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,uv,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,cg,y]
