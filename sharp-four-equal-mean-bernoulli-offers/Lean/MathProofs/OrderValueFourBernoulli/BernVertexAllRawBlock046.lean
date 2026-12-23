import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011001110 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 410252287) .sym) (.splitZ (.splitE (.splitP .sym .sym) (.splitP .sym .sym)) .sym)) .sym)
theorem AllVertexPart_r011001110 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001110 _ (by decide +kernel)
#print axioms AllVertexPart_r011001110
private def cert_AllVertexPart_r011001111 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 410252287) .sym) (.splitZ (.splitE (.splitP .sym .sym) (.splitP .sym .sym)) .sym)) .sym)
theorem AllVertexPart_r011001111 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001111 _ (by decide +kernel)
#print axioms AllVertexPart_r011001111
end FourBernoulliIntervals
