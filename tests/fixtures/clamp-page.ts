const clampPage = (page: number, pages: number): number => Math.max(1, Math.min(page, pages));

export default clampPage;
