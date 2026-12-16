import CoveringTheory.SpectrumTable
import CoveringTheory.TableInterval
import CoveringTheory.MenuOracle
import CoveringTheory.GapSearch

namespace CoveringTheory
variable {k j : ℕ} {b : Fin k} {x : Bool} {α δ e : ℚ}

def spectrumAlgorithm (b : Fin k) (x : Bool) (j : ℕ) (hj : capOK k x j)
    (F : Finset (BranchCode k)) (e : ℚ) : SpectrumData k :=
  spectrumTable b x j hj F e (tableInterval b x)

theorem constrained_spectrum (b : Fin k) (hk : 2 ≤ k) (hj : capOK k x j)
    (F : Finset (BranchCode k)) (he : 0 < e) :
    SpectrumLaw b x (constrained x j F) e (spectrumAlgorithm b x j hj F e) :=
  spectrum_table (tableInterval_law b x hk) hj F he

def integerTable (b : Fin k) (x : Bool) (T : SpectrumData k) : SpectrumData k :=
  T.image fun p => (integerRows b x p.1,p.2)

theorem integer_table_law {D : Set (AddSubgroup (Gamma k))} {T : SpectrumData k}
    (he : 0 < e) (h : SpectrumLaw b x D e T) :
    SpectrumLaw b false D e (integerTable b x T) := by
  apply spectrum_law he
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    simp only [integerRows_eq]
    exact h.2.1 q hq
  · intro y hy
    obtain ⟨p,hp,hv⟩ := Set.mem_iUnion₂.mp (h.2.2.1.1 hy)
    exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ hp,hv⟩

def menuAlgorithm (b : Fin k) (x : Bool) (j : ℕ) (α e : ℚ) :=
  approxMenu b x j (tableInterval b x) α e

theorem approximate_menu (b : Fin k) (x : Bool) (j : ℕ) (hk : 2 ≤ k)
    (α : ℚ) (he : 0 < e) : ApproxMenu b x j α e (menuAlgorithm b x j α e) :=
  approx_menu (tableInterval_law b x hk) j α he

def oracleMenuOfGap (hk : 2 ≤ k) (hg : LeftGap b x j α δ) :
    {M : Finset (RowTests k) // IntMenu b x j α M} :=
  let M := menuOfGap (tableInterval_law b x hk) hg
  ⟨M.val.image (integerRows b x),menu_integer_image M.property⟩

def oracleMenuOfPredicate (hk : 2 ≤ k) {f : RowTests k → Bool}
    (hf : IntPredicate b x j α f) : {M : Finset (RowTests k) // IntMenu b x j α M} :=
  let M := menuOfPredicate hk (tableInterval_law b x hk) (integer_to_predicate hf)
  ⟨M.val.image (integerRows b x),menu_integer_image M.property⟩

def oracleGapOfMenu (hk : 2 ≤ k) {M : Finset (RowTests k)} (hm : IntMenu b x j α M) :
    {δ : ℚ // LeftGap b x j α δ} :=
  gapOfMenu hk (tableInterval_law b x hk) (menu_presented_image hm)

def oraclePredicateOfMenu {M : Finset (RowTests k)} (hm : IntMenu b x j α M) :
    {f : RowTests k → Bool // IntPredicate b x j α f} :=
  ⟨readInteger M, menu_to_integer (menu_presented_image hm)⟩

def oracleGapOfPredicate (hk : 2 ≤ k) {f : RowTests k → Bool}
    (hf : IntPredicate b x j α f) : {δ : ℚ // LeftGap b x j α δ} :=
  oracleGapOfMenu hk (oracleMenuOfPredicate hk hf).property

def oraclePredicateOfGap (hk : 2 ≤ k) (hg : LeftGap b x j α δ) :
    {f : RowTests k → Bool // IntPredicate b x j α f} :=
  oraclePredicateOfMenu (oracleMenuOfGap hk hg).property

end CoveringTheory
