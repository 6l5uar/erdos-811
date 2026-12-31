import Erdos811.ZeroDensityBarriers
import Erdos811.PolygonAbelianBarriers

/-!
# Universal Slack-`+1` Omitted-Color Zero-Density Barrier Theorems (Erdős #811)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

Extends the zero-slack (`m = e(H)`) barriers in `ZeroDensityBarriers.lean` and
`PolygonAbelianBarriers.lean` to **strictly positive slack `m = e(H) + 1`** via a
1-line **Unique Omitted-Color Conservation Lemma**:

If a rainbow embedding into an abelian-group coloring of `m = e(H) + 1` colors
avoids all repair edges (characteristic 2) or the apex `∞` (odd prime `p`), then
the image of `E(H)` omits a unique color `c_*`, forcing `c_* = ∑_{e ∈ E(H)} (-col(e))`.
Whenever the degree-sum identity forces `c_*` to equal the color of an existing
edge `u w ∈ E(H)`, we obtain an immediate contradiction!

## Main Results
1. `HasPositiveRainbowDensityAt` — parameterized positive rainbow density at any `m`.
2. `unique_omitted_of_card_sub_one` — unique omitted element sum identity for any `AddCommGroup`.
3. `not_hasPositiveRainbowDensityAt_Z2d_slack1` — ALL `d ≥ 2`, `e(H) = 2^d - 1`,
   `oddVerts H = {u, w}` with `H.Adj u w` ⇒ `¬ HasPositiveRainbowDensityAt H (2^d)`.
   - Concrete `e = 7, m = 8` (slack `+1`) corollaries:
     `Domino`, `K_5 - P_4`, `C_5 ∪_e K_3`.
4. `not_hasPositiveRainbowDensityAt_Fpd_slack1` — ALL odd primes `p`, `d ≥ 1`,
   `e(H) = p^d - 1`, `deg u ≡ deg w ≡ -1 (mod p)` (all others `≡ 0`) with `H.Adj u w`
   ⇒ `¬ HasPositiveRainbowDensityAt H (p^d)`.
   - Concrete `e = 8, m = 9` (slack `+1`) corollary: `Ehf_` (planar, `K_4`-free, 2 triangles).
5. Bonus `e = 9, m = 9` zero-density corollaries on `PolygonBlowup(𝔽_3^2, s)`:
   - `Ehew` (2 non-3-divisible vertices, planar),
   - `Exf_` (4 non-3-divisible vertices, planar).
-/

namespace Erdos811.SlackOneZeroDensityBarriers

open Finset Erdos811 Erdos811.ZeroDensityBarriers Erdos811.PolygonAbelianBarriers
open scoped BigOperators

/-! ### 1. General Definitions & Unique Omitted-Color Lemma -/

/-- `H` has positive rainbow density at palette size `m` if there exists `ε > 0` such that
every sufficiently large balanced `m`-coloring of `K_{mt+1}` contains at least
`ε * n^{v(H)}` injective rainbow embeddings of `H`. -/
def HasPositiveRainbowDensityAt {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (m : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∀ c : BalancedColoring (m * t + 1) m t,
      ε * ((m * t + 1 : ℕ) : ℝ) ^ v ≤ ((rainbowEmbeddings c H).card : ℝ)

/-- In any finite type `α`, a finset `S` of cardinality `|α| - 1` omits a unique element `c_*`,
satisfying `c_* + ∑ x ∈ S, x = ∑ x : α, x` for any `AddCommGroup α`. -/
lemma unique_omitted_of_card_sub_one {α : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup α] (S : Finset α) (hcard : S.card + 1 = Fintype.card α) :
    ∃ cstar : α, cstar ∉ S ∧ cstar + ∑ x ∈ S, x = ∑ x : α, x := by
  have hcompl_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]
    omega
  rcases Finset.card_eq_one.mp hcompl_card with ⟨cstar, hcs⟩
  have hc_mem : cstar ∈ Finset.univ \ S := by rw [hcs]; exact Finset.mem_singleton_self cstar
  have hnot : cstar ∉ S := (Finset.mem_sdiff.mp hc_mem).2
  have huniv : insert cstar S = Finset.univ := by
    ext x
    simp only [mem_insert, mem_univ, iff_true]
    by_cases hx : x ∈ S
    · right; exact hx
    · left
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨mem_univ x, hx⟩
      rw [hcs] at this
      exact Finset.mem_singleton.mp this
  refine ⟨cstar, hnot, ?_⟩
  rw [← huniv, Finset.sum_insert hnot]

/-! ### 2. Characteristic-2 Slack-`+1` Omitted-Color Barrier (`e = 2^d - 1, m = 2^d`) -/

private lemma card_rainbowEmbeddings_le_Z2d_general {d k v e_cnt : ℕ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = e_cnt)
    (he_le : e_cnt ≤ 2 ^ d)
    (hhits : ∀ g : Fin v → Z2Vert d k,
      (∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        z2Col (g u₁) (g v₁) = z2Col (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂)) →
      ∃ u w : Fin v, H.Adj u w ∧ isZ2Repair (g u) (g w)) :
    (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).card ≤
      6 * 2 ^ d * (2 ^ d * (2 ^ d * k) + 1) ^ (v - 1) := by
  let n := 2 ^ d * (2 ^ d * k) + 1
  let m := 2 ^ d
  let s := 2 ^ d * k
  let eV : Z2Vert d k ≃ Fin n := Fintype.equivFinOfCardEq (card_Z2Vert d k)
  let eC : Z2Vec d ≃ Fin m := Fintype.equivFinOfCardEq (card_Z2Vec d)
  let R : Finset (Z2Vert d k × Z2Vert d k) :=
    Finset.univ.filter (fun p => isZ2Repair p.1 p.2)
  let E_ord : Finset (Fin v × Fin v) :=
    Finset.univ.filter (fun p => H.Adj p.1 p.2)
  have hcov : (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).card ≤
      ∑ uw ∈ E_ord, ∑ p ∈ R,
        (Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card := by
    have hmap : (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).card =
        ((rainbowEmbeddings (latinZ2dColoring d k hd hk) H).image (fun f u => eV.symm (f u))).card := by
      symm
      refine Finset.card_image_of_injective _ (fun f₁ f₂ h => ?_)
      funext u; exact eV.symm.injective (congrFun h u)
    rw [hmap]
    let bigU : Finset (Fin v → Z2Vert d k) :=
      E_ord.biUnion (fun uw => R.biUnion (fun p =>
        Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)))
    have hsub : (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).image (fun f u => eV.symm (f u)) ⊆ bigU := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
      have hrain := (mem_filter.mp hf).2.2
      have hrain_g : ∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
          z2Col (eV.symm (f u₁)) (eV.symm (f v₁)) = z2Col (eV.symm (f u₂)) (eV.symm (f v₂)) →
          s(u₁, v₁) = s(u₂, v₂) := fun u₁ v₁ u₂ v₂ h₁ h₂ hc =>
        hrain u₁ v₁ u₂ v₂ h₁ h₂ (congrArg eC hc)
      rcases hhits (fun u => eV.symm (f u)) hrain_g with ⟨u, w, huw, hrep⟩
      refine mem_biUnion.mpr ⟨(u, w), mem_filter.mpr ⟨mem_univ _, huw⟩, ?_⟩
      refine mem_biUnion.mpr ⟨(eV.symm (f u), eV.symm (f w)), mem_filter.mpr ⟨mem_univ _, hrep⟩, ?_⟩
      simp
    calc ((rainbowEmbeddings (latinZ2dColoring d k hd hk) H).image (fun f u => eV.symm (f u))).card
        ≤ bigU.card := Finset.card_le_card hsub
      _ ≤ ∑ uw ∈ E_ord, (R.biUnion (fun p =>
            Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ uw ∈ E_ord, ∑ p ∈ R,
            (Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
  have hfib : ∀ uw ∈ E_ord, ∀ p ∈ R,
      (Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card ≤
        n ^ (v - 2) := by
    intro uw huw p _
    have hne : uw.1 ≠ uw.2 := H.ne_of_adj (mem_filter.mp huw).2
    let rem : Finset (Fin v) := (Finset.univ.erase uw.1).erase uw.2
    have hrem_card : rem.card = v - 2 := by
      have h2 : uw.2 ∈ Finset.univ.erase uw.1 := Finset.mem_erase.mpr ⟨hne.symm, mem_univ _⟩
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hcard_eq : (Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card ≤
        Fintype.card ({x : Fin v // x ∈ rem} → Z2Vert d k) := by
      refine Finset.card_le_card_of_injOn (fun g x => g x.1) (fun _ _ => mem_univ _) ?_
      intro g₁ hg₁ g₂ hg₂ heq
      have h₁ := (mem_filter.mp hg₁).2
      have h₂ := (mem_filter.mp hg₂).2
      funext u
      by_cases h_u1 : u = uw.1
      · subst h_u1; exact h₁.1.trans h₂.1.symm
      · by_cases h_u2 : u = uw.2
        · subst h_u2; exact h₁.2.trans h₂.2.symm
        · have hmem : u ∈ rem := Finset.mem_erase.mpr ⟨h_u2, Finset.mem_erase.mpr ⟨h_u1, mem_univ _⟩⟩
          exact congrFun heq ⟨u, hmem⟩
    refine le_trans hcard_eq (le_of_eq ?_)
    rw [Fintype.card_fun, Fintype.card_coe, hrem_card, card_Z2Vert d k]
  have hEord_le : E_ord.card ≤ 2 * m := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    have : E_ord.card = ∑ u : Fin v, H.degree u := by
      simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
      change (Finset.univ.filter (fun p : Fin v × Fin v => H.Adj p.1 p.2)).card = _
      rw [Finset.card_filter, Fintype.sum_prod_type]
      congr 1; funext u
      rw [← Finset.card_filter]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [this, hhand, he]
    exact Nat.mul_le_mul_left 2 he_le
  have hR_card : R.card ≤ 3 * s * (m - 1) := card_z2Repair_le d k
  have hsm_le : s * (m - 1) ≤ n := by
    calc s * (m - 1) ≤ s * m := Nat.mul_le_mul_left s (Nat.sub_le _ _)
      _ = m * s := mul_comm _ _
      _ ≤ m * s + 1 := Nat.le_succ _
  calc (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).card
      ≤ ∑ uw ∈ E_ord, ∑ _p ∈ R, n ^ (v - 2) :=
        le_trans hcov (Finset.sum_le_sum fun uw huw => Finset.sum_le_sum fun p hp => hfib uw huw p hp)
    _ = E_ord.card * (R.card * n ^ (v - 2)) := by simp [Finset.sum_const, smul_eq_mul]
    _ = E_ord.card * R.card * n ^ (v - 2) := by ring
    _ ≤ (2 * m) * (3 * n) * n ^ (v - 2) := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul hEord_le ?_)
        calc R.card ≤ 3 * (s * (m - 1)) := by linarith
          _ ≤ 3 * n := Nat.mul_le_mul_left 3 hsm_le
    _ = 6 * m * (n * n ^ (v - 2)) := by ring
    _ = 6 * m * n ^ (v - 1) := by
        congr 1
        have hv_eq : v - 1 = (v - 2) + 1 := by omega
        rw [hv_eq, pow_succ']

/-- **Universal Characteristic-2 Slack-`+1` Omitted-Color Barrier (`∀ d ≥ 2`)**:
Every `(2^d - 1)`-edge graph `H` (`v ≥ 2`) with exactly two odd-degree vertices `u ≠ w`
that are **adjacent** (`H.Adj u w`) has **zero rainbow density at palette size `m = 2^d`**
(slack `+1`!). -/
theorem not_hasPositiveRainbowDensityAt_Z2d_slack1 {d v : ℕ} (hd : 2 ≤ d) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = 2 ^ d - 1)
    (u w : Fin v) (huw : u ≠ w) (hodd : oddVerts H = {u, w}) (hadj : H.Adj u w) :
    ¬ HasPositiveRainbowDensityAt H (2 ^ d) := by
  have hhits : ∀ (k : ℕ) (g : Fin v → Z2Vert d k),
      (∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        z2Col (g u₁) (g v₁) = z2Col (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂)) →
      ∃ a b : Fin v, H.Adj a b ∧ isZ2Repair (g a) (g b) := by
    intro k g hrain
    by_contra hno
    push Not at hno
    let colEdge : Sym2 (Fin v) → Z2Vec d :=
      Sym2.lift ⟨fun a b => z2Col (g a) (g b), fun a b => z2Col_symm (g a) (g b)⟩
    have hinj : Set.InjOn colEdge (H.edgeFinset : Set (Sym2 (Fin v))) := by
      intro e₁ he₁ e₂ he₂ hc
      refine Sym2.ind (fun a₁ b₁ h₁ => Sym2.ind (fun a₂ b₂ h₂ hcol => ?_) e₂ he₂) e₁ he₁ hc
      exact hrain a₁ b₁ a₂ b₂ (SimpleGraph.mem_edgeFinset.mp h₁) (SimpleGraph.mem_edgeFinset.mp h₂)
        (by simpa [colEdge] using hcol)
    have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have himg_card : (H.edgeFinset.image colEdge).card + 1 = Fintype.card (Z2Vec d) := by
      rw [Finset.card_image_of_injOn hinj, he, card_Z2Vec]
      omega
    rcases unique_omitted_of_card_sub_one (H.edgeFinset.image colEdge) himg_card with
      ⟨cstar, hcnot, hcsum⟩
    have hsum_img : ∑ z ∈ H.edgeFinset.image colEdge, z =
        ∑ e ∈ H.edgeFinset, edgeZ2Sum (fun x => z2Label (g x)) e := by
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      refine Finset.sum_congr rfl fun e he_mem => ?_
      refine Sym2.ind (fun a b h => ?_) e he_mem
      exact z2Col_eq_add_of_not_repair (hno a b (SimpleGraph.mem_edgeFinset.mp h))
    rw [hsum_img, sum_edges_z2Vec_eq_sum_oddVerts H (fun x => z2Label (g x)),
      hodd, Finset.sum_pair huw, z2_sum_univ_eq_zero hd] at hcsum
    have hc_eq : cstar = z2Label (g u) + z2Label (g w) := z2_eq_of_add_eq_zero hcsum
    have hmem_img : z2Label (g u) + z2Label (g w) ∈ H.edgeFinset.image colEdge := by
      refine Finset.mem_image.mpr ⟨s(u, w), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      exact z2Col_eq_add_of_not_repair (hno u w hadj)
    exact hcnot (hc_eq ▸ hmem_img)
  rintro ⟨ε, hε, t₀, ht₀⟩
  let m := 2 ^ d
  have hm_pos : 0 < m := by positivity
  obtain ⟨k0, hk0⟩ := exists_nat_gt ((6 : ℝ) / ε)
  let k := max 1 (max t₀ k0)
  have hk1 : 1 ≤ k := le_max_left _ _
  have ht_ge : t₀ ≤ m * k := by
    calc t₀ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
      _ = 1 * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right k hm_pos
  have hk_ge_k0 : k0 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  let n := m * (m * k) + 1
  have hlb : ε * (n : ℝ) ^ v ≤
      ((rainbowEmbeddings (latinZ2dColoring d k (by omega) hk1) H).card : ℝ) := by
    simpa [n, m] using ht₀ (m * k) ht_ge (latinZ2dColoring d k (by omega) hk1)
  have hub_nat := card_rainbowEmbeddings_le_Z2d_general (by omega : 1 ≤ d) hk1 hv H he
    (Nat.sub_le _ _) (hhits k)
  have hub : ((rainbowEmbeddings (latinZ2dColoring d k (by omega) hk1) H).card : ℝ) ≤
      (6 * m : ℝ) * (n : ℝ) ^ (v - 1) := by
    exact_mod_cast hub_nat
  have hcomb : ε * (n : ℝ) ^ v ≤ (6 * m : ℝ) * (n : ℝ) ^ (v - 1) := le_trans hlb hub
  have hpow : (n : ℝ) ^ v = (n : ℝ) * (n : ℝ) ^ (v - 1) := by
    have : v = (v - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hpow, ← mul_assoc] at hcomb
  have hlin : ε * (n : ℝ) ≤ (6 * m : ℝ) := le_of_mul_le_mul_right hcomb (by positivity)
  have hgt : (6 * m : ℝ) < ε * (n : ℝ) := by
    have h1 : (6 : ℝ) < ε * (k : ℝ) := by
      have : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_k0
      have : (6 : ℝ) / ε < (k : ℝ) := lt_of_lt_of_le hk0 this
      have := (div_lt_iff₀ hε).mp this
      linarith
    have h2 : (m : ℝ) * (k : ℝ) < (n : ℝ) := by
      have : m * k < n := by
        calc m * k = 1 * (m * k) := by ring
          _ ≤ m * (m * k) := Nat.mul_le_mul_right _ hm_pos
          _ < m * (m * k) + 1 := Nat.lt_succ_self _
      exact_mod_cast this
    nlinarith
  linarith

/-! ### 3. Odd-Prime Slack-`+1` Omitted-Color Barrier (`e = p^d - 1, m = p^d`) -/

private lemma card_rainbowEmbeddings_le_hits_apex_general {p d s v : ℕ} [NeZero p]
    (hp : p % 2 = 1) (hs : 1 ≤ s) (_hv : 1 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (S : Finset (Fin v))
    (hhits : ∀ g : Fin v → PolygonVert p d s, Function.Injective g →
      (∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        polyColRaw p d s (g u₁) (g v₁) = polyColRaw p d s (g u₂) (g v₂) →
        s(u₁, v₁) = s(u₂, v₂)) →
      ∃ u ∈ S, g u = none) :
    (rainbowEmbeddings (polygonBlowupColoring p d s hp hs) H).card ≤
      S.card * (p ^ d * s + 1) ^ (v - 1) := by
  classical
  let n := p ^ d * s + 1
  let eV := vertEquiv p d s
  let apexFin : Fin n := eV.symm none
  have hcov : rainbowEmbeddings (polygonBlowupColoring p d s hp hs) H ⊆
      S.biUnion (fun u => Finset.univ.filter (fun f : Fin v → Fin n => f u = apexFin)) := by
    intro f hf
    rw [rainbowEmbeddings, mem_filter] at hf
    rcases hhits (fun x => eV (f x)) (eV.injective.comp hf.2.1)
      (fun u₁ v₁ u₂ v₂ h1 h2 hc => hf.2.2 u₁ v₁ u₂ v₂ h1 h2 (congrArg (colEquiv p d) hc))
      with ⟨u, huS, hgu⟩
    exact mem_biUnion.mpr ⟨u, huS, mem_filter.mpr ⟨mem_univ _, eV.injective (by simpa [apexFin] using hgu)⟩⟩
  have hfib : ∀ u ∈ S,
      (Finset.univ.filter (fun f : Fin v → Fin n => f u = apexFin)).card ≤ n ^ (v - 1) := by
    intro u _
    let rem : Finset (Fin v) := Finset.univ.erase u
    have hrem : rem.card = v - 1 := by simp [rem]
    have hcard : (Finset.univ.filter (fun f : Fin v → Fin n => f u = apexFin)).card ≤
        Fintype.card (rem → Fin n) := by
      refine Finset.card_le_card_of_injOn (fun f (x : rem) => f x.1) (fun _ _ => mem_univ _) ?_
      intro f₁ h₁ f₂ h₂ heq
      funext w
      by_cases hw : w = u
      · subst hw; exact (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
      · exact congrFun heq ⟨w, mem_erase.mpr ⟨hw, mem_univ _⟩⟩
    exact le_trans hcard (le_of_eq (by rw [Fintype.card_fun, Fintype.card_coe, hrem, Fintype.card_fin]))
  calc (rainbowEmbeddings (polygonBlowupColoring p d s hp hs) H).card
      ≤ (S.biUnion (fun u => Finset.univ.filter (fun f : Fin v → Fin n => f u = apexFin))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ u ∈ S, (Finset.univ.filter (fun f : Fin v → Fin n => f u = apexFin)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, n ^ (v - 1) := Finset.sum_le_sum hfib
    _ = S.card * n ^ (v - 1) := by simp [Finset.sum_const, smul_eq_mul]

/-- **Universal Odd-Prime Characteristic-`p` Slack-`+1` Omitted-Color Barrier**:
For ANY odd prime `p`, ANY `d ≥ 1`, and ANY `(p^d - 1)`-edge graph `H` (`v ≥ 2`) with
exactly two adjacent vertices `u ≠ w` satisfying `deg u ≡ deg w ≡ -1 (mod p)` and
`deg z ≡ 0 (mod p)` for all `z ∉ {u, w}`, `H` has **zero rainbow density at `m = p^d`**
(slack `+1`!). -/
theorem not_hasPositiveRainbowDensityAt_Fpd_slack1 {p d v : ℕ} [Fact p.Prime]
    (hp : p % 2 = 1) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = p ^ d - 1)
    (u w : Fin v) (huw : u ≠ w) (hadj : H.Adj u w)
    (hdu : (H.degree u : ZMod p) = -1)
    (hdw : (H.degree w : ZMod p) = -1)
    (hdz : ∀ z : Fin v, z ≠ u → z ≠ w → (H.degree z : ZMod p) = 0) :
    ¬ HasPositiveRainbowDensityAt H (p ^ d) := by
  have hhits : ∀ (s : ℕ) (g : Fin v → PolygonVert p d s), Function.Injective g →
      (∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        polyColRaw p d s (g u₁) (g v₁) = polyColRaw p d s (g u₂) (g v₂) →
        s(u₁, v₁) = s(u₂, v₂)) →
      ∃ z ∈ (Finset.univ : Finset (Fin v)), g z = none := by
    intro s g _hinj hdiff
    by_contra hno
    push Not at hno
    let L : Fin v → FpVec p d := fun x => match g x with | none => 0 | some px => px.1
    have hcol_L : ∀ a b : Fin v, polyColRaw p d s (g a) (g b) = L a + L b := fun a b => by
      have ha := hno a (mem_univ _); have hb := hno b (mem_univ _)
      cases hga : g a with
      | none => exact (ha hga).elim
      | some pa =>
        cases hgb : g b with
        | none => exact (hb hgb).elim
        | some pb => simp [L, hga, hgb, polyColRaw]
    let colEdge : Sym2 (Fin v) → FpVec p d :=
      Sym2.lift ⟨fun x y => L x + L y, fun x y => add_comm (L x) (L y)⟩
    have hinj : Set.InjOn colEdge (H.edgeFinset : Set (Sym2 (Fin v))) := by
      intro e₁ he₁ e₂ he₂ hc
      refine Sym2.ind (fun a₁ b₁ h₁ => Sym2.ind (fun a₂ b₂ h₂ hcol => ?_) e₂ he₂) e₁ he₁ hc
      exact hdiff a₁ b₁ a₂ b₂ (SimpleGraph.mem_edgeFinset.mp h₁) (SimpleGraph.mem_edgeFinset.mp h₂)
        (by rw [hcol_L, hcol_L]; exact hcol)
    have hpd_pos : 1 ≤ p ^ d := Nat.one_le_pow d p (NeZero.pos p)
    have himg_card : (H.edgeFinset.image colEdge).card + 1 = Fintype.card (FpVec p d) := by
      rw [Finset.card_image_of_injOn hinj, he, card_FpVec]
      omega
    rcases unique_omitted_of_card_sub_one (H.edgeFinset.image colEdge) himg_card with
      ⟨cstar, hcnot, hcsum⟩
    have hsum_img : ∑ z ∈ H.edgeFinset.image colEdge, z =
        ∑ e ∈ H.edgeFinset, colEdge e :=
      Finset.sum_image (fun x hx y hy h => hinj hx hy h)
    have hdeg_sum : ∑ x : Fin v, (H.degree x : ZMod p) • L x = -(L u + L w) := by
      have hsub : ∑ x : Fin v, (H.degree x : ZMod p) • L x =
          ∑ x ∈ ({u, w} : Finset (Fin v)), (H.degree x : ZMod p) • L x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        have hzu : z ≠ u := fun h => hz (by simp [h])
        have hzw : z ≠ w := fun h => hz (by simp [h])
        simp [hdz z hzu hzw]
      rw [hsub, Finset.sum_pair huw, hdu, hdw]
      simp [neg_add_rev, add_comm]
    rw [hsum_img, sum_edges_fpVec_eq_sum_deg_odd hp H L, hdeg_sum,
      sum_univ_fpVec_eq_zero hp] at hcsum
    have hc_eq : cstar = L u + L w := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hcsum)
    have hmem_img : L u + L w ∈ H.edgeFinset.image colEdge :=
      Finset.mem_image.mpr ⟨s(u, w), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
    exact hcnot (hc_eq ▸ hmem_img)
  rintro ⟨ε, hε, t₀, ht₀⟩
  let m := p ^ d
  have hm_pos : 0 < m := Nat.pow_pos (NeZero.pos p)
  obtain ⟨s0, hs0⟩ := exists_nat_gt (((Finset.univ : Finset (Fin v)).card : ℝ) / ε)
  let s := max 1 (max t₀ s0)
  have hs1 : 1 ≤ s := le_max_left _ _
  have ht_ge : t₀ ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs_ge : s0 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  let n := m * s + 1
  have hlb : ε * (n : ℝ) ^ v ≤
      ((rainbowEmbeddings (polygonBlowupColoring p d s hp hs1) H).card : ℝ) := by
    simpa [n, m] using ht₀ s ht_ge (polygonBlowupColoring p d s hp hs1)
  have hub : ((rainbowEmbeddings (polygonBlowupColoring p d s hp hs1) H).card : ℝ) ≤
      ((Finset.univ : Finset (Fin v)).card : ℝ) * (n : ℝ) ^ (v - 1) := by
    exact_mod_cast card_rainbowEmbeddings_le_hits_apex_general hp hs1 (by omega) H Finset.univ (hhits s)
  have hcomb : ε * (n : ℝ) ^ v ≤
      ((Finset.univ : Finset (Fin v)).card : ℝ) * (n : ℝ) ^ (v - 1) := le_trans hlb hub
  have hn_pow : (n : ℝ) ^ v = (n : ℝ) * (n : ℝ) ^ (v - 1) := by
    have : v = (v - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hn_pow] at hcomb
  have hεn : ε * (n : ℝ) ≤ ((Finset.univ : Finset (Fin v)).card : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) ^ (v - 1) := by positivity
    nlinarith
  have hsn : (s : ℝ) < (n : ℝ) := by
    have : s < m * s + 1 := by have := Nat.le_mul_of_pos_left s hm_pos; omega
    exact_mod_cast this
  have hs0_lt : ((Finset.univ : Finset (Fin v)).card : ℝ) < ε * (s : ℝ) := by
    have h3 : ((Finset.univ : Finset (Fin v)).card : ℝ) / ε < (s : ℝ) :=
      lt_of_lt_of_le hs0 (by exact_mod_cast hs_ge)
    have := (div_lt_iff₀ hε).mp h3
    linarith
  nlinarith

/-! ### 4. Concrete Slack-`+1` (`e = 7, m = 8` & `e = 8, m = 9`) and `e = 9, m = 9` Corollaries -/

private lemma deg_eq_filter_card {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (u : Fin v) :
    H.degree u = (Finset.univ.filter (fun w : Fin v => H.Adj u w)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

private lemma card_edges_eq_half_sum_deg {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    {m : ℕ} (h : ∑ u : Fin v, H.degree u = 2 * m) : H.edgeFinset.card = m := by
  have hhand := H.sum_degrees_eq_twice_card_edges
  omega

/-- **Domino** (`v = 6, e = 7`, two `C_4`s sharing an edge; planar, bipartite, 2-degenerate). -/
abbrev graphDomino : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,1)]

/-- **`K_5 - P_4`** (`v = 5, e = 7`, complement is path `1-3-4-2`; fan `0 ∨ P_4`, planar, `K_4`-free). -/
abbrev graphK5MinusP4 : SimpleGraph (Fin 5) :=
  graphOfEdges 5 [(0,1),(0,2),(0,3),(0,4),(1,4),(2,3),(1,2)]

/-- **`C_5 ∪_e K_3`** (`v = 6, e = 7`, planar 2-core `EZEG`). -/
abbrev graphC5K3Edge : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,1)]

/-- **`Ehf_`** (`v = 6, e = 8`, planar, `K_4`-free, 2 triangles; `m = 9` slack-`+1` barrier!). -/
abbrev graphEhf : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,4),(0,5),(1,2),(1,5),(2,3),(2,5),(3,4)]

/-- **`Ehew`** (`v = 6, e = 9`, planar; zero-density barrier on `PolygonBlowup(𝔽_3^2, s)`). -/
abbrev graphEhew : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,4),(0,5),(1,2),(2,3),(2,5),(3,4),(3,5),(4,5)]

/-- **`Exf_`** (`v = 6, e = 9`, planar; zero-density barrier on `PolygonBlowup(𝔽_3^2, s)`). -/
abbrev graphExf : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,1),(0,2),(0,4),(0,5),(1,2),(1,5),(2,3),(2,5),(3,4)]

/-- **Domino (`e = 7`) has ZERO rainbow density at slack `+1` (`m = 8`)!** -/
theorem not_hasPositiveRainbowDensityAt_Domino_m8 :
    ¬ HasPositiveRainbowDensityAt graphDomino 8 := by
  have hdeg : ∀ u : Fin 6, graphDomino.degree u =
      (match u.val with | 0 => 3 | 1 => 3 | _ => 2) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  have he : graphDomino.edgeFinset.card = 2 ^ 3 - 1 :=
    card_edges_eq_half_sum_deg graphDomino (by simp_rw [hdeg]; decide)
  have hodd : oddVerts graphDomino = {0, 1} := by
    ext u; simp only [oddVerts, mem_filter, mem_univ, true_and, hdeg]
    fin_cases u <;> decide
  exact not_hasPositiveRainbowDensityAt_Z2d_slack1 (d := 3) (by omega) (by omega)
    graphDomino he 0 1 (by decide) hodd (by decide)

/-- **`K_5 - P_4` (`e = 7`) has ZERO rainbow density at slack `+1` (`m = 8`)!** -/
theorem not_hasPositiveRainbowDensityAt_K5MinusP4_m8 :
    ¬ HasPositiveRainbowDensityAt graphK5MinusP4 8 := by
  have hdeg : ∀ u : Fin 5, graphK5MinusP4.degree u =
      (match u.val with | 0 => 4 | 1 => 3 | 2 => 3 | _ => 2) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  have he : graphK5MinusP4.edgeFinset.card = 2 ^ 3 - 1 :=
    card_edges_eq_half_sum_deg graphK5MinusP4 (by simp_rw [hdeg]; decide)
  have hodd : oddVerts graphK5MinusP4 = {1, 2} := by
    ext u; simp only [oddVerts, mem_filter, mem_univ, true_and, hdeg]
    fin_cases u <;> decide
  exact not_hasPositiveRainbowDensityAt_Z2d_slack1 (d := 3) (by omega) (by omega)
    graphK5MinusP4 he 1 2 (by decide) hodd (by decide)

/-- **`C_5 ∪_e K_3` (`e = 7`) has ZERO rainbow density at slack `+1` (`m = 8`)!** -/
theorem not_hasPositiveRainbowDensityAt_C5K3Edge_m8 :
    ¬ HasPositiveRainbowDensityAt graphC5K3Edge 8 := by
  have hdeg : ∀ u : Fin 6, graphC5K3Edge.degree u =
      (match u.val with | 0 => 3 | 1 => 3 | _ => 2) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  have he : graphC5K3Edge.edgeFinset.card = 2 ^ 3 - 1 :=
    card_edges_eq_half_sum_deg graphC5K3Edge (by simp_rw [hdeg]; decide)
  have hodd : oddVerts graphC5K3Edge = {0, 1} := by
    ext u; simp only [oddVerts, mem_filter, mem_univ, true_and, hdeg]
    fin_cases u <;> decide
  exact not_hasPositiveRainbowDensityAt_Z2d_slack1 (d := 3) (by omega) (by omega)
    graphC5K3Edge he 0 1 (by decide) hodd (by decide)

/-- **`Ehf_` (`e = 8`, planar, `K_4`-free) has ZERO rainbow density at slack `+1` (`m = 9`)!** -/
theorem not_hasPositiveRainbowDensityAt_Ehf_m9 :
    ¬ HasPositiveRainbowDensityAt graphEhf 9 := by
  have hdeg : ∀ u : Fin 6, graphEhf.degree u =
      (match u.val with | 3 => 2 | 4 => 2 | _ => 3) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  have he : graphEhf.edgeFinset.card = 3 ^ 2 - 1 :=
    card_edges_eq_half_sum_deg graphEhf (by simp_rw [hdeg]; decide)
  exact not_hasPositiveRainbowDensityAt_Fpd_slack1 (p := 3) (d := 2) (by decide) (by omega)
    graphEhf he 3 4 (by decide) (by decide)
    (by rw [hdeg]; decide)
    (by rw [hdeg]; decide)
    (by intro z h3 h4; rw [hdeg]; fin_cases z <;> simp_all <;> decide)

/-- **`Ehew` (`e = 9`, planar) has ZERO rainbow density at `m = 9` (via `PolygonBlowup(𝔽_3^2, s)`)!** -/
theorem not_hasPositiveRainbowDensity_Ehew : ¬ HasPositiveRainbowDensity graphEhew := by
  have hdeg : ∀ u : Fin 6, graphEhew.degree u =
      (match u.val with | 1 => 2 | 5 => 4 | _ => 3) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  have he : graphEhew.edgeFinset.card = 3 ^ 2 :=
    card_edges_eq_half_sum_deg graphEhew (by simp_rw [hdeg]; decide)
  have hnz : Finset.univ.filter (fun u : Fin 6 => (graphEhew.degree u : ZMod 3) ≠ 0) = {1, 5} := by
    ext u; simp only [mem_filter, mem_univ, true_and, hdeg]
    fin_cases u <;> decide
  exact not_hasPositiveRainbowDensity_of_two_mod_p (p := 3) (d := 2) (by decide) (by omega)
    graphEhew he 1 5 2 (by decide) hnz (by decide) (by decide)

/-- **`Exf_` (`e = 9`, planar) has ZERO rainbow density at `m = 9` (via `PolygonBlowup(𝔽_3^2, s)`)!** -/
theorem not_hasPositiveRainbowDensity_Exf : ¬ HasPositiveRainbowDensity graphExf := by
  have hdeg : ∀ u : Fin 6, graphExf.degree u =
      (match u.val with | 0 => 4 | 2 => 4 | 3 => 2 | 4 => 2 | _ => 3) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  have he : graphExf.edgeFinset.card = 3 ^ 2 :=
    card_edges_eq_half_sum_deg graphExf (by simp_rw [hdeg]; decide)
  have hnz : Finset.univ.filter (fun u : Fin 6 => (graphExf.degree u : ZMod 3) ≠ 0) = {0, 2, 3, 4} := by
    ext u; simp only [mem_filter, mem_univ, true_and, hdeg]
    fin_cases u <;> decide
  exact not_hasPositiveRainbowDensity_of_four_mod_p (p := 3) (d := 2) (by decide) (by omega)
    graphExf he 0 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hnz
    (by rw [hdeg, hdeg]; decide)
    (by rw [hdeg, hdeg]; decide)
    (by rw [hdeg, hdeg]; decide)
    (by decide) (by decide)

end Erdos811.SlackOneZeroDensityBarriers
