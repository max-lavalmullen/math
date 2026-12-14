import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 0 12 = some ⟨-3433016328745190005825703365797199092,-304222084123712305430720827613228550⟩ := by decide +kernel
theorem chunk010_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 12 12 = some ⟨-17188823164535525363529945464158839589,-2885269560935348962650114526484266994⟩ := by decide +kernel
theorem chunk010_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 24 12 = some ⟨-30974693161278588565281747460897981425,-5778035997073743393318370491300333657⟩ := by decide +kernel
theorem chunk010_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 36 12 = some ⟨-34075047766506848403848839882815544664,-5885101744734870236976050673652916254⟩ := by decide +kernel
theorem chunk010_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 48 12 = some ⟨-26120496220814400809493064107103720309,-4078288937467366854676529364938154075⟩ := by decide +kernel
theorem chunk010_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 60 12 = some ⟨-15016880087818426251671755724916452349,-2057047320015014985478336749192604938⟩ := by decide +kernel
theorem chunk010_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 72 12 = some ⟨-6682117221843476659875634738185857600,-805934527602243348559823658346695452⟩ := by decide +kernel
theorem chunk010_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 84 12 = some ⟨-2361389088410652358567604247971281480,-250886824841212465185112786083003612⟩ := by decide +kernel
theorem chunk010_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 96 12 = some ⟨-671647168509150946522366279968842401,-63437656598891854857179609589416421⟩ := by decide +kernel
theorem chunk010_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 108 12 = some ⟨-155975475086616731894387421122052085,-13152027511350159655892329515143272⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk010_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 96 12 12 chunk010_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 84 12 24 chunk010_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 72 12 36 chunk010_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 60 12 48 chunk010_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 48 12 60 chunk010_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 36 12 72 chunk010_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 24 12 84 chunk010_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 12 12 96 chunk010_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 10 0 12 108 chunk010_00 h01
  exact h00
theorem chunk011_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 0 12 = some ⟨-4514508175224196292540320798403612911,-456615022424163132423582072352343432⟩ := by decide +kernel
theorem chunk011_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 12 12 = some ⟨-21930095356535694498888936010982491599,-4175840386107498260165521926023929985⟩ := by decide +kernel
theorem chunk011_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 24 12 = some ⟨-38755540308410868244886546698199227344,-7828211176058731934166827807038166890⟩ := by decide +kernel
theorem chunk011_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 36 12 = some ⟨-41667658722766246348683680604338514866,-7833015668037104789264127744363864366⟩ := by decide +kernel
theorem chunk011_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 48 12 = some ⟨-31094490410161692798187267068428014539,-5154630990394238316738387730715565275⟩ := by decide +kernel
theorem chunk011_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 60 12 = some ⟨-17260720529417306975250453966762666845,-2516079088837239809294012164735995803⟩ := by decide +kernel
theorem chunk011_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 72 12 = some ⟨-7426930741239491203153741134217862561,-945795667908437256500618938215938121⟩ := by decide +kernel
theorem chunk011_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 84 12 = some ⟨-2529620818515256250714818525391011919,-283662966540610553667615850265991175⟩ := by decide +kernel
theorem chunk011_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 96 12 = some ⟨-692541980291751779764784583978783135,-68937324016081260212181441013240984⟩ := by decide +kernel
theorem chunk011_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 108 12 = some ⟨-155217306048713564236773635007305169,-13722769480852645443700447480878186⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk011_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 96 12 12 chunk011_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 84 12 24 chunk011_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 72 12 36 chunk011_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 60 12 48 chunk011_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 48 12 60 chunk011_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 36 12 72 chunk011_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 24 12 84 chunk011_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 12 12 96 chunk011_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 11 0 12 108 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
