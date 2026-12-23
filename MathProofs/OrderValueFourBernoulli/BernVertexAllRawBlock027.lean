import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011000100 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.splitE (.splitP .sym (.vertex 376697855)) (.splitP .sym (.vertex 376697855))) (.vertex 309588991)) .sym))
theorem AllVertexPart_r011000100 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000100 _ (by decide +kernel)
#print axioms AllVertexPart_r011000100
private def cert_AllVertexPart_r011000101 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.splitE (.splitP .sym (.vertex 376697855)) (.splitP .sym (.vertex 376959999))) (.vertex 309588991)) .sym))
theorem AllVertexPart_r011000101 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000101 _ (by decide +kernel)
#print axioms AllVertexPart_r011000101
end FourBernoulliIntervals
