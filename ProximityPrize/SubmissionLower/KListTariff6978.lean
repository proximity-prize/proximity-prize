import ProximityPrize.SubmissionLower.KListCompanion6978
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

section Z6978KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala6978.ProfileList

open i4 Finset
open P5_8 (Jn Gq donorCaps tariffShape tW)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48467 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨31, 0, 0⟩ < donorMargin := by
  refine excluded (n := 201) (v := 431011443016) (cofactor_zero 31) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨30, 1, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 425331198838) (cofactor_index 30 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨28, 2, 0⟩ < donorMargin := by
  refine excluded (n := 223) (v := 431122227911) (cofactor_index 28 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨26, 3, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 433670819173) (cofactor_index 26 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨24, 4, 0⟩ < donorMargin := by
  refine excluded (n := 260) (v := 431351046574) (cofactor_index 24 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨21, 5, 0⟩ < donorMargin := by
  refine excluded (n := 297) (v := 433454327505) (cofactor_index 21 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨17, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 429884611026) (cofactor_index 17 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨10, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 429937255720) (cofactor_index 10 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨4, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 411638205300) (cofactor_index 4 8 (by decide)) ?_ (by decide)
  decide +kernel
private def cutoff : ℕ → ℕ
  | 0 => 31
  | 1 => 30
  | 2 => 28
  | 3 => 26
  | 4 => 24
  | 5 => 21
  | 6 => 17
  | _ => 10

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 7 ∧ b < cutoff j := by
  have hj : j ≤ 7 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 4)
      (show 4 ≤ b by omega) (show 8 ≤ j by omega) cutoff_8
  have hc : (gap A + 2) * Gq ⟨cutoff j, j, 0⟩ < donorMargin := by
    interval_cases j
    all_goals simp only [cutoff]
    · exact cutoff_0
    · exact cutoff_1
    · exact cutoff_2
    · exact cutoff_3
    · exact cutoff_4
    · exact cutoff_5
    · exact cutoff_6
    · exact cutoff_7
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨27262249, 7995181, 3538851⟩ := by
  have ha : a₀ small = 27262249 := rfl
  have hd : D small = 7995181 := rfl
  have he : e small = 3538851 := by
    have hx : t * (small.C - 1) + k - 2 = 3538851 := rfl
    have hy : D small / 2 = 3997590 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 49089046354883313 := by decide +kernel

private def fee (r n : ℕ) := 82608 * r + 48465 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨27262249, 7995181, 3538851⟩) (componentCap a) + 49089046354883313

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82608 := rfl
  have hgap : gap A = 48465 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 5593877259549429957

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 5593877259549429957)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 31 0 0 :=
  0x314018e37ee10c8 |+| 0x311abbd8e03e5c5 |+| 0x30f55ece41b3564 |+| 0x30d002ddfc3873a |+| 0x30aaa6edb6ece54 |+| 0x30854afd71d0ab2 |+| 0x305fef0d2ce3c54 |+| 0x303a931ce82633a |+| 0x3015372ca397f64 |+| 0x2fefdb3c5f390d2 |+| 0x2fca7f4c1b09784 |+| 0x2fa5235bd70937a |+| 0x2f7fc76b93384b4 |+| 0x2f5a6b7b4f96b32 |+| 0x2f350f8b0c246f4 |+| 0x2f0fb39ac8e17fa |+| 0x2eea57aa85cde44 |+| 0x2ec4fbba42e99d2 |+| 0x2e9f9fca0034aa4 |+| 0x2e7a43d9bdaf0ba |+| 0x2e54e7e97b58c14 |+| 0x2e2f8bf93931cb2 |+| 0x2e0a3008f73a294 |+| 0x2de4d418b571dba |+| 0x2dbf782873d8e24 |+| 0x2d9a1c38326f3d2 |+| 0x2d74c047f134ec4 |+| 0x2d4f6457b029efa |+| 0x2d2a08676f4e474 |+| 0x2d04ac772ea1f32 |+| 0x2cdf5086ee24f34 |+| done
private theorem cost_1_0 : Band 1 30 1 0 :=
  0x3067dfe51395bb5 |+| 0x30428b5c8a63774 |+| 0x301d37ee5a4156a |+| 0x2ff7e4802a4e8a4 |+| 0x2fd29111fa8b122 |+| 0x2fad3da3caf6ee4 |+| 0x2f87ea359b921ea |+| 0x2f6296c76c5ca34 |+| 0x2f3d43593d567c2 |+| 0x2f17efeb0e7fa94 |+| 0x2ef29c7cdfd82aa |+| 0x2ecd490eb160004 |+| 0x2ea7f5a083172a2 |+| 0x2e82a23254fda84 |+| 0x2e5d4ec427137aa |+| 0x2e37fb55f958a14 |+| 0x2e12a7e7cbcd1c2 |+| 0x2ded54799e70eb4 |+| 0x2dc8010b71440ea |+| 0x2da2ad9d4446864 |+| 0x2d7d5a2f1778522 |+| 0x2d5806c0ead9724 |+| 0x2d32b352be69e6a |+| 0x2d0d5fe49229af4 |+| 0x2ce80c766618cc2 |+| 0x2cc2b9083a373d4 |+| 0x2c9d659a0e8502a |+| 0x2c78122be3021c4 |+| 0x2c52bebdb7ae8a2 |+| done
private theorem cost_2_0 : Band 2 28 2 0 :=
  0x2f8f166b9af9274 |+| 0x2f69cc99d83795a |+| 0x2f4482c815a5584 |+| 0x2f1f38f653426f2 |+| 0x2ef9ef24910eda4 |+| 0x2ed4a552cf0a99a |+| 0x2eaf5b810d35ad4 |+| 0x2e8a11af4b90152 |+| 0x2e64c7dd8a19d14 |+| 0x2e3f7e0bc8d2e1a |+| 0x2e1a343a07bb464 |+| 0x2df4ea6846d2ff2 |+| 0x2dcfa096861a0c4 |+| 0x2daa56c4c5906da |+| 0x2d850cf30536234 |+| 0x2d5fc321450b2d2 |+| 0x2d3a794f850f8b4 |+| 0x2d152f7dc5433da |+| 0x2cefe5ac05a6444 |+| 0x2cca9bda46389f2 |+| 0x2ca5520886fa4e4 |+| 0x2c800836c7eb51a |+| 0x2c5abe65090ba94 |+| 0x2c3574934a5b552 |+| 0x2c102ac18bda554 |+| 0x2beae0efcd88a9a |+| done
private theorem cost_2_1 : Band 1 28 2 1 :=
  0x31d23eae7ff2cb7 |+| 0x31acf4dcbc28e36 |+| 0x345db2288fafa7d |+| 0x370e6f746365c08 |+| 0x39bf2cc0374b2d7 |+| 0x3c6fea0c0b5feea |+| 0x3f20a757dfa4041 |+| 0x41d164a3b4176dc |+| 0x448221ef88ba2bb |+| 0x4732df3b5d8c3de |+| 0x49e39c87328da45 |+| 0x4c9459d307be5f0 |+| 0x4f45171edd1e6df |+| 0x51f5d46ab2add12 |+| 0x54a691b6886c889 |+| 0x57574f025e5a944 |+| 0x5a080c4e3477f43 |+| 0x5cb8c99a0ac4a86 |+| 0x5f6986e5e140b0d |+| 0x621a4431b7ec0d8 |+| 0x64cb017d8ec6be7 |+| 0x677bbec965d0c3a |+| 0x6a2c7c153d0a1d1 |+| 0x6cdd39611472cac |+| 0x6f8df6acec0accb |+| 0x723eb3f8c3d222e |+| 0x74ef71449bc8cd5 |+| done
private theorem cost_3_0 : Band 3 26 3 0 :=
  0x2eb70c38a55828a |+| 0x2e91cb8a4f54ff4 |+| 0x2e6c8adbf9812a2 |+| 0x2e474a2da3dca94 |+| 0x2e22097f4e677ca |+| 0x2dfcc8d0f921a44 |+| 0x2dd78822a40b202 |+| 0x2db247744f23f04 |+| 0x2d8d06c5fa6c14a |+| 0x2d67c617a5e38d4 |+| 0x2d428569518a5a2 |+| 0x2d1d44bafd607b4 |+| 0x2cf8040ca965f0a |+| 0x2cd2c35e559aba4 |+| 0x2cad82b001fed82 |+| 0x2c884201ae924a4 |+| 0x2c6301535b5510a |+| 0x2c3dc0a508472b4 |+| 0x2c187ff6b5689a2 |+| 0x2bf33f4862b95d4 |+| 0x2bcdfe9a103974a |+| 0x2ba8bdebbde8e04 |+| 0x2b837d3d6bc7a02 |+| done
private theorem cost_3_1 : Band 2 26 3 1 :=
  0x3f285952254795c |+| 0x3f03180276ee19d |+| 0x4b7893e0a2d5aa8 |+| 0x57ee0fbeceec8f7 |+| 0x64638b9cfb32c8a |+| 0x70d9077b27a8561 |+| 0x7d4e8359544d37c |+| 0x89c3ff3781216db |+| 0x96397b15ae24f7e |+| 0xa2aef6f3db57d65 |+| 0xaf2472d208ba090 |+| 0xbb99eeb0364b8ff |+| 0xc80f6a8e640c6b2 |+| 0xd484e66c91fc9a9 |+| 0xe0fa624ac01c1e4 |+| 0xed6fde28ee6af63 |+| 0xf9e55a071ce9226 |+| 0x1065ad5e54b96a2d |+| 0x112d051c37a73778 |+| 0x11f45cda1a97fa07 |+| 0x12bbb497fd8bb1da |+| 0x13830c55e0825ef1 |+| 0x144a6413c37c014c |+| 0x1511bbd1a67898eb |+| done
private theorem cost_4_0 : Band 4 24 4 0 :=
  0x2ddeab3531cee74 |+| 0x2db974c4a091f32 |+| 0x2d943e540f84534 |+| 0x2d6f07e37ea607a |+| 0x2d49d172edf7104 |+| 0x2d249b025d776d2 |+| 0x2cff6491cd271e4 |+| 0x2cda2e213d0623a |+| 0x2cb4f7b0ad147d4 |+| 0x2c8fc1401d522b2 |+| 0x2c6a8acf8dbf2d4 |+| 0x2c45545efe5b83a |+| 0x2c201dee6f272e4 |+| 0x2bfae77de0222d2 |+| 0x2bd5b10d514c804 |+| 0x2bb07a9cc2a627a |+| 0x2b8b442c342f234 |+| 0x2b660dbba5e7732 |+| 0x2b40d74b17cf174 |+| 0x2b1ba0da89e60fa |+| done
private theorem cost_4_1 : Band 3 24 4 1 :=
  0x56e3efa6f97e2d5 |+| 0x56beb7f3b89cea8 |+| 0x6d499e8c918e6c7 |+| 0x83d485256aaf42a |+| 0x9a5f6bbe43ff6d1 |+| 0xb0ea52571d7eebc |+| 0xc77538eff72dbeb |+| 0xde001f88d10be5e |+| 0xf48b0621ab19615 |+| 0x10b15ecba8556310 |+| 0x121a0d3535fc254f |+| 0x1382bb9ec3a5dcd2 |+| 0x14eb6a0851528999 |+| 0x16541871df022ba4 |+| 0x17bcc6db6cb4c2f3 |+| 0x19257544fa6a4f86 |+| 0x1a8e23ae8822d15d |+| 0x1bf6d21815de4878 |+| 0x1d5f8081a39cb4d7 |+| 0x1ec82eeb315e167a |+| 0x2030dd54bf226d61 |+| done
private theorem cost_4_2 : Band 2 24 4 2 :=
  0x69da6a2cfae8224 |+| 0x69b5339411f7025 |+| 0x698ffcfb291d8c8 |+| 0x8a80efe8985a9a7 |+| 0xab71e2d608844da |+| 0xcc62d5c3799aa61 |+| 0xed53c8b0eb9da3c |+| 0x10e44bb9e5e8d46b |+| 0x12f35ae8bd2698ee |+| 0x15026a17947327c5 |+| 0x171179466bce80f0 |+| 0x192088754338a46f |+| 0x1b2f97a41ab19242 |+| 0x1d3ea6d2f2394a69 |+| 0x1f4db601c9cfcce4 |+| 0x215cc530a17519b3 |+| 0x236bd45f792930d6 |+| 0x257ae38e50ec124d |+| 0x2789f2bd28bdbe18 |+| 0x299901ec009e3437 |+| 0x2ba8111ad88d74aa |+| 0x2db72049b08b7f71 |+| done
private theorem cost_5_0 : Band 5 21 5 0 :=
  0x2cf01c97d929ea2 |+| 0x2ccaf0650cb32b4 |+| 0x2ca5c432406bc0a |+| 0x2c8097ff7453aa4 |+| 0x2c5b6bcca86ae82 |+| 0x2c363f99dcb17a4 |+| 0x2c111367112760a |+| 0x2bebe73445cc9b4 |+| 0x2bc6bb017aa12a2 |+| 0x2ba18eceafa50d4 |+| 0x2b7c629be4d844a |+| 0x2b5736691a3ad04 |+| 0x2b320a364fccb02 |+| 0x2b0cde03858de44 |+| 0x2ae7b1d0bb7e6ca |+| 0x2ac2859df19e494 |+| done
private theorem cost_5_1 : Band 4 21 5 1 :=
  0x78b5a51de1861a2 |+| 0x789075ecb615437 |+| 0x9930c625e408e9a |+| 0xb9d1165f122be41 |+| 0xda716698407e32c |+| 0xfb11b6d16effd5b |+| 0x11bb2070a9db0cce |+| 0x13c525743cc91185 |+| 0x15cf2a77cfba0b80 |+| 0x17d92f7b62adfabf |+| 0x19e3347ef5a4df42 |+| 0x1bed3982889eb909 |+| 0x1df73e861b9b8814 |+| 0x20014389ae9b4c63 |+| 0x220b488d419e05f6 |+| 0x24154d90d4a3b4cd |+| 0x261f529467ac58e8 |+| done
private theorem cost_5_2 : Band 3 21 5 2 :=
  0xb3605d9a16482ff |+| 0xb33b2f8342c77c2 |+| 0xb316016c6f5e727 |+| 0xecebc3063fbef1a |+| 0x126c184a0110c161 |+| 0x160974639e345dfc |+| 0x19a6d07d3b66c4eb |+| 0x1d442c96d8a7f62e |+| 0x20e188b075f7f1c5 |+| 0x247ee4ca1356b7b0 |+| 0x281c40e3b0c447ef |+| 0x2bb99cfd4e40a282 |+| 0x2f56f916ebcbc769 |+| 0x32f455308965b6a4 |+| 0x3691b14a270e7033 |+| 0x3a2f0d63c4c5f416 |+| 0x3dcc697d628c424d |+| 0x4169c59700615ad8 |+| done
private theorem cost_6_0 : Band 6 17 6 0 :=
  0x2c1807fecf404a4 |+| 0x2bf2e609c78fc0a |+| 0x2bcdc414c00e8b4 |+| 0x2ba8a21fb8bcaa2 |+| 0x2b83802ab19a1d4 |+| 0x2b5e5e35aaa6e4a |+| 0x2b393c40a3e3004 |+| 0x2b141a4b9d4e702 |+| 0x2aeef85696e9344 |+| 0x2ac9d66190b34ca |+| 0x2aa4b46c8aacb94 |+| done
private theorem cost_6_1 : Band 5 17 6 1 :=
  0xa49c644133e9803 |+| 0xa4773eac75f0e2a |+| 0xcf2cf9a050ee7a1 |+| 0xf9e2b4942c1b65c |+| 0x124986f880777a5b |+| 0x14f4e2a7be30339e |+| 0x17a03e56fbebe225 |+| 0x1a4b9a0639aa85f0 |+| 0x1cf6f5b5776c1eff |+| 0x1fa25164b530ad52 |+| 0x224dad13f2f830e9 |+| 0x24f908c330c2a9c4 |+| done
private theorem cost_6_2 : Band 4 17 6 2 :=
  0x116bc87e065ee07e |+| 0x116976365ffe58d3 |+| 0x116723eeb99f4bca |+| 0x1697d7b5a2021d21 |+| 0x1bc88b7c8a73b8cc |+| 0x20f93f4372f41ecb |+| 0x2629f30a5b834f1e |+| 0x2b5aa6d1442149c5 |+| 0x308b5a982cce0ec0 |+| 0x35bc0e5f15899e0f |+| 0x3aecc225fe53f7b2 |+| 0x401d75ece72d1ba9 |+| 0x454e29b3d01509f4 |+| done
private theorem cost_6_3 : Band 3 17 6 3 :=
  0x1341923874c48720 |+| 0x133f400273e301a3 |+| 0x133cedcc7302f6c8 |+| 0x133a9b967224668f |+| 0x1911b1007c1c2524 |+| 0x1ee8c66a863a582d |+| 0x24bfdbd4907effaa |+| 0x2a96f13e9aea1b9b |+| 0x306e06a8a57bac00 |+| 0x36451c12b033b0d9 |+| 0x3c1c317cbb122a26 |+| 0x41f346e6c61717e7 |+| 0x47ca5c50d1427a1c |+| 0x4da171badc9450c5 |+| done
private theorem cost_7_0 : Band 7 10 7 0 :=
  0x2b29c5cbe03aeea |+| 0x2b04ae149d509a4 |+| 0x2adf965d5a959a2 |+| done
private theorem cost_7_1 : Band 6 10 7 1 :=
  0xda8256478974e68 |+| 0xda5d3a4f38f4821 |+| 0x10f285ffdc0fc0ac |+| 0x143f385ac4932e7b |+| done
private theorem cost_7_2 : Band 5 10 7 2 :=
  0x1934ee162d227da1 |+| 0x19329c56a818fcb8 |+| 0x19304a972310f671 |+| 0x1ff455f9b150145c |+| 0x26b8615c3f9dfc9b |+| done
private theorem cost_7_3 : Band 4 10 7 3 :=
  0x1e72f38a044dd1af |+| 0x1e70a1dc24c352f4 |+| 0x1e6e502e453a4edb |+| 0x1e6bfe8065b2c564 |+| 0x26c3622781efe36d |+| 0x2f1ac5ce9e5375ea |+| done
private theorem total_le {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 5593877259549429957 := by
  have hc' : c ≤ j / 2 := by omega
  interval_cases j
  all_goals interval_cases c
  · exact cost_0_0 b (by omega) hb
  · exact cost_1_0 b (by omega) hb
  · exact cost_2_0 b (by omega) hb
  · exact cost_2_1 b (by omega) hb
  · exact cost_3_0 b (by omega) hb
  · exact cost_3_1 b (by omega) hb
  · exact cost_4_0 b (by omega) hb
  · exact cost_4_1 b (by omega) hb
  · exact cost_4_2 b (by omega) hb
  · exact cost_5_0 b (by omega) hb
  · exact cost_5_1 b (by omega) hb
  · exact cost_5_2 b (by omega) hb
  · exact cost_6_0 b (by omega) hb
  · exact cost_6_1 b (by omega) hb
  · exact cost_6_2 b (by omega) hb
  · exact cost_6_3 b (by omega) hb
  · exact cost_7_0 b (by omega) hb
  · exact cost_7_1 b (by omega) hb
  · exact cost_7_2 b (by omega) hb
  · exact cost_7_3 b (by omega) hb

theorem list_tariff (a : Jn)
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee small < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  rw [total_eq]
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Koala6978.ProfileList
end Z6978KListTariff
