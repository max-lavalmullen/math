import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r01110 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.splitE (.splitP (.splitQ (.vertex 2684354559) (.vertex 2608592895)) .sym) (.splitP (.vertex 2675963903) .sym)) .sym) (.vertex 2608592895)) .sym)
theorem AllVertexPart_r01110 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨140737488355328,281474976710656⟩,⟨140737488355328,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01110 _ (by decide +kernel)
#print axioms AllVertexPart_r01110
private def cert_AllVertexPart_r011110000 : BernAllVtxCert := (.splitP (.splitQ (.vertex 2684354559) (.vertex 2608855039)) .sym)
theorem AllVertexPart_r011110000 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011110000 _ (by decide +kernel)
#print axioms AllVertexPart_r011110000
end FourBernoulliIntervals
