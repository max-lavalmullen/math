import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011001010 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 485751807) .sym) (.splitZ (.splitE (.vertex 477361151) (.splitP (.vertex 477361151) .sym)) .sym)) .sym)
theorem AllVertexPart_r011001010 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001010 _ (by decide +kernel)
#print axioms AllVertexPart_r011001010
private def cert_AllVertexPart_r011001011 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.splitE (.vertex 485751807) (.splitP (.vertex 485751807) .sym)) .sym) (.splitZ (.vertex 477887487) .sym)) .sym)
theorem AllVertexPart_r011001011 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001011 _ (by decide +kernel)
#print axioms AllVertexPart_r011001011
end FourBernoulliIntervals
